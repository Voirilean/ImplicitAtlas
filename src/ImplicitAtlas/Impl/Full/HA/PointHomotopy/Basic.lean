import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.OnGenerators
import ImplicitAtlas.Impl.Full.HA.StandardShuffleRegression

/-!
# Homotopy invariance of point-local homology and the cross-product unit

This file proves the two facts about the implicit-atlas point-local homology groups
`pointH` that feed the orientation-comparison card `PRATLAS-ORI-COMPARE`.

* `pointMap_eq_of_homotopy` (Hatcher, *Algebraic Topology*, Thm 2.10 and Prop 2.19):
  a homotopy `H : X × I → Y` between maps `f, g : X → Y` that keeps the puncture
  (`z ≠ x → H (z, t) ≠ y`) induces the same map `pointH R x n → pointH R y n` at both ends.
  The proof is the prism operator: the chain `c × ι` (product with the identity
  `1`-simplex `ι` of the interval), pushed forward along `H`, has boundary
  `(-1)^n (g_* c - f_* c)`; the boundary identity is the proved relative shuffle
  Leibniz rule `RelativeShuffleLeibniz`.

* `exists_pointCross_unit` (Pardon, Rem. 4.2.2): on a one-point space the class `ε` of the
  constant `0`-simplex is a right unit for the point cross product: for the insertion
  `i : z ↦ (z, v)`, `a × ε = i_* a`. Both facts use the explicit formula for shuffling with a
  zero-degree chain (`relativeShuffle_apply_single` at `q = 0`: the unique horizontal path).
-/

open CategoryTheory HomologicalComplex
open scoped TensorProduct
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.StandardShuffleRegression
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz

namespace ImplicitAtlas.Full.HA.Impl.PointHomotopy

noncomputable section

set_option maxHeartbeats 1000000

/-! ### Zero-degree shuffles -/

section Zero

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every lattice path has rank `k` at step `k`. -/
private theorem rank {p q : ℕ} (π : LatticePath p q) (k : Fin (p + q + 1)) :
    (π.pos k).1.val + (π.pos k).2.val = k.val := by
  have key : ∀ (m : ℕ) (k : Fin (p + q + 1)), k.val = m → (π.pos k).1.val + (π.pos k).2.val = m := by
    intro m
    induction m with
    | zero =>
        intro k hk
        have hk0 : k = 0 := Fin.ext (by simpa using hk)
        rw [hk0]
        simp [π.start]
    | succ m ih =>
        intro k hk
        have hlt : m < p + q := by
          have := k.isLt
          omega
        have hk' : k = (Fin.succ ⟨m, hlt⟩ : Fin (p + q + 1)) := Fin.ext hk
        rw [hk']
        obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := π.step ⟨m, hlt⟩
        · have h := ih (Fin.castSucc ⟨m, hlt⟩) rfl
          rw [h1, h2]
          omega
        · have h := ih (Fin.castSucc ⟨m, hlt⟩) rfl
          rw [h1, h2]
          omega
  exact key k.val k rfl

/-- The horizontal lattice path from `(0,0)` to `(n,0)`. -/
private def horizontal (n : ℕ) : LatticePath n 0 where
  pos k := (k, 0)
  start := rfl
  stop := rfl
  step _ := Or.inl ⟨rfl, rfl⟩

private theorem path_ext {p q : ℕ} {π ρ : LatticePath p q} (h : ∀ k, π.pos k = ρ.pos k) :
    π = ρ := by
  cases π
  cases ρ
  congr
  exact funext h

private theorem second_zero {p : ℕ} (π : LatticePath p 0) (k : Fin (p + 0 + 1)) :
    (π.pos k).2.val = 0 := by
  have h := (π.pos k).2.isLt
  omega

/-- There is a unique lattice path ending at height zero. -/
private instance uniqueH (n : ℕ) : Unique (LatticePath n 0) where
  default := horizontal n
  uniq π := path_ext fun k => Prod.ext (Fin.ext (by
    have h1 := rank π k
    have h2 := second_zero π k
    simp only [horizontal]
    omega)) (Fin.ext (by
    have h2 := second_zero π k
    simp only [horizontal, Fin.val_zero]
    omega))

/-- The unique point of `Δ[0]`. -/
private def vertex : stdSimplex 0 := ⟨fun _ => 1, by change (∑ _ : Fin 1, (1 : NNReal)) = 1; simp⟩

private theorem point (x : stdSimplex 0) : x = vertex := by
  have hp : x.val (0 : Fin 1) = 1 := by
    have h : ∑ k : Fin 1, x.val k = 1 := x.2
    simpa using h
  refine Subtype.ext (funext fun (i : Fin 1) => ?_)
  have h0 : i = 0 := Fin.ext (by have := i.isLt; omega)
  rw [h0]
  exact hp

private theorem bary (n : ℕ) (u : stdSimplex n) (i : Fin (n + 1)) :
    (∑ k : Fin (n + 1), u.val k * (if k = i then 1 else 0)) = u.val i := by
  simp

/-- The right insertion `x ↦ (x, τ (vertex))`. -/
private def right (τ : C(stdSimplex 0, Y)) : C(X, X × Y) :=
  ⟨fun x => (x, τ vertex), continuous_prod_mk.mpr ⟨continuous_id, continuous_const⟩⟩

private theorem rightEval (n : ℕ) (σ : C(stdSimplex n, X)) (τ : C(stdSimplex 0, Y))
    (u : stdSimplex n) : shuffleSimplex (horizontal n) σ τ u = right τ (σ u) :=
  Prod.ext (congrArg σ (Subtype.ext (funext fun i => bary n u i))) (congrArg τ (point _))

private theorem rightMem (A : Set X) (B : Set Y) (τ : C(stdSimplex 0, Y)) :
    Set.MapsTo (right τ) A (relativeShuffleSet A B) := fun _ ha => Or.inl ⟨ha, Set.mem_univ _⟩

/-- Induction on relative singular chains. -/
private theorem onGenerators (A : Set X) (p : ℕ) {P : (singularPair R A).X p → Prop}
    (x : (singularPair R A).X p) (hz : P 0) (ha : ∀ u v, P u → P v → P (u + v))
    (hs : ∀ (σ : C(stdSimplex p, X)) (a : R),
      P (((singularPairProj R A).f p).hom' (Finsupp.single σ a))) : P x := by
  obtain ⟨w, rfl⟩ := singularPairProj_surjective R A p x
  refine Finsupp.induction_linear (p := fun c => P (((singularPairProj R A).f p).hom' c)) w ?_ ?_ hs
  · dsimp only; rwa [map_zero]
  · intro u v hu hv; rw [map_add]; exact ha _ _ hu hv

/-- Shuffling with a zero-degree chain is pushforward along the right insertion. -/
private theorem rightShuffle (A : Set X) (B : Set Y) (n : ℕ) (τ : C(stdSimplex 0, Y)) (s : R)
    (a : (singularPair R A).X n) :
    relativeShuffle R A B n 0 a (((singularPairProj R B).f 0).hom' (Finsupp.single τ s)) =
      s • ((pairMap R A (relativeShuffleSet A B) (right τ) (rightMem A B τ)).f n).hom' a := by
  induction a using onGenerators A n
  · simp
  · rename_i u v hu hv
    simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]
  · rename_i σ r
    have inv : (horizontal n).invCount = 0 := by simp [LatticePath.invCount, horizontal]
    have e : shuffleSimplex (horizontal n) σ τ = (right τ).comp σ := ContinuousMap.ext (rightEval n σ τ)
    rw [relativeShuffle_apply_single, Fintype.sum_unique, adjoin_pairMap_f,
      adjoin_relativeChainMap_single, ← map_smul, Finsupp.smul_single]
    simp only [show (default : LatticePath n 0) = horizontal n from rfl, Nat.zero_mul, Nat.mul_zero,
      zero_add, inv, pow_zero, mul_one, smul_eq_mul, mul_comm r s, e]
    rfl

/-- The insertion `x ↦ (x, y)`. -/
private def ins (y : Y) : C(X, X × Y) :=
  ⟨fun z => (z, y), continuous_prod_mk.mpr ⟨continuous_id, continuous_const⟩⟩

private theorem insMem (A : Set X) (B : Set Y) (y : Y) :
    Set.MapsTo (ins y) A (relativeShuffleSet A B) := fun _ ha => Or.inl ⟨ha, Set.mem_univ _⟩

private theorem right_const (X : Type) [TopologicalSpace X] (y : Y) :
    right (X := X) (ContinuousMap.const (stdSimplex 0) y) = ins (X := X) y := by
  refine ContinuousMap.ext fun z => ?_
  rfl

/-- Point maps only depend on the underlying continuous map. -/
private theorem pairMap_congr {A : Set X} {B : Set Y} {f f' : C(X, Y)} (e : f = f')
    (hf : Set.MapsTo f A B) (hf' : Set.MapsTo f' A B) : pairMap R A B f hf = pairMap R A B f' hf' := by
  subst e
  rfl

/-- Shuffling with a constant zero-degree chain is pushforward along the insertion. -/
private theorem rightShuffle_const (A : Set X) (B : Set Y) (n : ℕ) (y : Y) (s : R)
    (c : (singularPair R A).X n) :
    relativeShuffle R A B n 0 c (((singularPairProj R B).f 0).hom'
        (Finsupp.single (ContinuousMap.const (stdSimplex 0) y) s)) =
      s • ((pairMap R A (relativeShuffleSet A B) (ins y) (insMem A B y)).f n).hom' c := by
  rw [rightShuffle A B n (ContinuousMap.const (stdSimplex 0) y) s c]
  refine congrArg (fun z => s • z) ?_
  exact congrArg (fun m : singularPair R A ⟶ singularPair R (relativeShuffleSet A B) =>
    (m.f n).hom' c) (pairMap_congr (right_const X y) (rightMem A B _) (insMem A B y))

end Zero

/-! ### The interval and the prism operator -/

section Prism

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The basic zero-degree chain at a point `y`. -/
private def ptChain (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] (y : Y) :
    (singularPair R (∅ : Set Y)).X 0 :=
  ((singularPairProj R (∅ : Set Y)).f 0).hom' (Finsupp.single (ContinuousMap.const (stdSimplex 0) y) 1)

private theorem intervalMap_le (u : stdSimplex 1) : ((u.val (1 : Fin 2) : NNReal) : ℝ) ≤ 1 := by
  have h : ((u.val (0 : Fin 2) : NNReal) : ℝ) + ((u.val (1 : Fin 2) : NNReal) : ℝ) = 1 := by
    have h' : ∑ k : Fin 2, u.val k = 1 := u.2
    rw [Fin.sum_univ_two] at h'
    exact_mod_cast h'
  exact (le_add_of_nonneg_left (NNReal.coe_nonneg _)).trans (by rw [h])

private theorem intervalMap_cont :
    Continuous (fun u : stdSimplex 1 => ((u.val (1 : Fin 2) : NNReal) : ℝ)) :=
  NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)

/-- The identity parametrisation of the unit interval. -/
private def intervalMap : C(stdSimplex 1, unitInterval) :=
  ⟨fun u => ⟨((u.val (1 : Fin 2) : NNReal) : ℝ), NNReal.coe_nonneg _, intervalMap_le u⟩,
    Continuous.subtype_mk intervalMap_cont _⟩

private theorem vtx_one : (vtx 1 1).val (1 : Fin 2) = (1 : NNReal) := by simp [vtx]

private theorem vtx_zero : (vtx 1 0).val (1 : Fin 2) = (0 : NNReal) := by simp [vtx]

private theorem intervalMap_one : intervalMap (vtx 1 1) = (1 : unitInterval) := by
  refine Subtype.ext ?_
  show (((vtx 1 1).val (1 : Fin 2) : NNReal) : ℝ) = ((1 : unitInterval) : ℝ)
  rw [vtx_one, NNReal.coe_one]
  rfl

private theorem intervalMap_zero : intervalMap (vtx 1 0) = (0 : unitInterval) := by
  refine Subtype.ext ?_
  show (((vtx 1 0).val (1 : Fin 2) : NNReal) : ℝ) = ((0 : unitInterval) : ℝ)
  rw [vtx_zero, NNReal.coe_zero]
  rfl

private theorem face_zero : intervalMap.comp (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2))) =
    ContinuousMap.const (stdSimplex 0) (1 : unitInterval) := by
  refine ContinuousMap.ext fun p => ?_
  have h := face_point (0 : Fin 2) p
  have hs : ((0 : Fin 2).succAbove 0 : Fin 2) = 1 := by decide
  show intervalMap ((SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2))) p) = (1 : unitInterval)
  rw [h, hs, intervalMap_one]

private theorem face_one : intervalMap.comp (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2))) =
    ContinuousMap.const (stdSimplex 0) (0 : unitInterval) := by
  refine ContinuousMap.ext fun p => ?_
  have h := face_point (1 : Fin 2) p
  have hs : ((1 : Fin 2).succAbove 0 : Fin 2) = 0 := by decide
  show intervalMap ((SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2))) p) = (0 : unitInterval)
  rw [h, hs, intervalMap_zero]

/-- The `1`-chain of the interval, parametrised by the identity. -/
private def intervalChain (R : Type) [CommRing R] : (singularPair R (∅ : Set unitInterval)).X (0 + 1) :=
  ((singularPairProj R (∅ : Set unitInterval)).f (0 + 1)).hom' (Finsupp.single intervalMap 1)

/-- The boundary of the interval chain is the end point minus the start point. -/
private theorem intervalChain_boundary (R : Type) [CommRing R] :
    ((singularPair R (∅ : Set unitInterval)).d (0 + 1) 0).hom' (intervalChain R) =
      ptChain R (1 : unitInterval) - ptChain R (0 : unitInterval) := by
  simp only [intervalChain]
  rw [ImplicitAtlas.Full.VA.OnGenerators.pair_d_single R ∅ 0 intervalMap 1, Fin.sum_univ_two]
  show ((-1 : ℤ) ^ (0 : ℕ)) • ((singularPairProj R (∅ : Set unitInterval)).f 0).hom'
        (Finsupp.single (intervalMap.comp (SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin 2)))) 1) +
      ((-1 : ℤ) ^ (1 : ℕ)) • ((singularPairProj R (∅ : Set unitInterval)).f 0).hom'
        (Finsupp.single (intervalMap.comp (SimplexCategory.toTop.map (SimplexCategory.δ (1 : Fin 2)))) 1) =
      ptChain R (1 : unitInterval) - ptChain R (0 : unitInterval)
  have hneg : ∀ x : (singularPair R (∅ : Set unitInterval)).X 0, ((-1 : ℤ) • x) = -x := fun x => by simp
  have hone : ∀ x : (singularPair R (∅ : Set unitInterval)).X 0, ((1 : ℤ) • x) = x := fun x => by simp
  rw [pow_zero, hone, pow_one, hneg, face_zero, face_one, sub_eq_add_neg]
  rfl

/-- The prism chain `c × ι` has boundary `(-1)^n • (c × ε¹ - c × ε⁰)`. -/
private theorem prism_boundary_chain (h : RelativeShuffleLeibniz R) (A : Set X) (n : ℕ)
    (c : (singularPair R A).X n) (hc : ∀ m, ((singularPair R A).d n m).hom' c = 0) :
    ((singularPair R (relativeShuffleSet A (∅ : Set unitInterval))).d (n + 1) n).hom'
      (relativeShuffle R A (∅ : Set unitInterval) n 1 c (intervalChain R)) =
      (-1 : R) ^ n • (relativeShuffle R A (∅ : Set unitInterval) n 0 c (ptChain R (1 : unitInterval)) -
        relativeShuffle R A (∅ : Set unitInterval) n 0 c (ptChain R (0 : unitInterval))) := by
  cases n with
  | zero =>
      have hleib := (h A (∅ : Set unitInterval)).2.1 0 c (intervalChain R)
      rw [intervalChain_boundary, map_sub] at hleib
      show ((singularPair R (relativeShuffleSet A (∅ : Set unitInterval))).d (0 + (0 + 1)) (0 + 0)).hom'
        (relativeShuffle R A (∅ : Set unitInterval) 0 (0 + 1) c (intervalChain R)) = _
      rw [hleib]
      simp only [ptChain, pow_zero, one_smul]
  | succ m =>
      have hleib := (h A (∅ : Set unitInterval)).1 m 0 c (intervalChain R)
      simp only [hc m, map_zero, LinearMap.zero_apply, zero_add, intervalChain_boundary, map_sub] at hleib
      show ((singularPair R (relativeShuffleSet A (∅ : Set unitInterval))).d (m + 1 + (0 + 1)) (m + 1 + 0)).hom'
        (relativeShuffle R A (∅ : Set unitInterval) (m + 1) (0 + 1) c (intervalChain R)) = _
      rw [hleib]

/-- The prism chain pushed forward along `H`: its boundary is `(-1)^n • ((H₁)_* c - (H₀)_* c)`. -/
private theorem prism_pushed (h : RelativeShuffleLeibniz R) (A : Set X) (B : Set Y)
    (H : C(X × unitInterval, Y))
    (hH : Set.MapsTo H (relativeShuffleSet A (∅ : Set unitInterval)) B) (n : ℕ)
    (c : (singularPair R A).X n) (hc : ∀ m, ((singularPair R A).d n m).hom' c = 0) :
    ((singularPair R B).d (n + 1) n).hom
      (((pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f (n + 1)).hom'
        (relativeShuffle R A (∅ : Set unitInterval) n 1 c (intervalChain R))) =
      (-1 : R) ^ n • (((pairMap R A B (H.comp (ins (1 : unitInterval)))
          (hH.comp (insMem A (∅ : Set unitInterval) (1 : unitInterval)))).f n).hom' c -
        ((pairMap R A B (H.comp (ins (0 : unitInterval)))
          (hH.comp (insMem A (∅ : Set unitInterval) (0 : unitInterval)))).f n).hom' c) := by
  have hcomm := (pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).comm (n + 1) n
  have e1 : ((singularPair R B).d (n + 1) n).hom
      (((pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f (n + 1)).hom'
        (relativeShuffle R A (∅ : Set unitInterval) n 1 c (intervalChain R))) =
      ((pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n).hom'
        (((singularPair R (relativeShuffleSet A (∅ : Set unitInterval))).d (n + 1) n).hom'
          (relativeShuffle R A (∅ : Set unitInterval) n 1 c (intervalChain R))) :=
    congrArg (fun m => m.hom (relativeShuffle R A (∅ : Set unitInterval) n 1 c (intervalChain R))) hcomm
  rw [e1, prism_boundary_chain h A n c hc]
  simp only [ptChain]
  rw [map_smul, map_sub, rightShuffle_const, rightShuffle_const, one_smul, one_smul]
  refine congrArg (fun z => (-1 : R) ^ n • z) ?_
  have hcomp1 : ((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (1 : unitInterval))
        (insMem A (∅ : Set unitInterval) (1 : unitInterval))).f n ≫
      (pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n) =
      (pairMap R A B (H.comp (ins (1 : unitInterval)))
        (hH.comp (insMem A (∅ : Set unitInterval) (1 : unitInterval)))).f n :=
    congrArg (fun m => m.f n) (pairMap_comp R A _ B (ins (1 : unitInterval)) H
      (insMem A (∅ : Set unitInterval) (1 : unitInterval)) hH)
  have hcomp0 : ((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (0 : unitInterval))
        (insMem A (∅ : Set unitInterval) (0 : unitInterval))).f n ≫
      (pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n) =
      (pairMap R A B (H.comp (ins (0 : unitInterval)))
        (hH.comp (insMem A (∅ : Set unitInterval) (0 : unitInterval)))).f n :=
    congrArg (fun m => m.f n) (pairMap_comp R A _ B (ins (0 : unitInterval)) H
      (insMem A (∅ : Set unitInterval) (0 : unitInterval)) hH)
  show ((pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n).hom'
      (((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (1 : unitInterval))
        (insMem A (∅ : Set unitInterval) (1 : unitInterval))).f n).hom' c) -
    ((pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n).hom'
      (((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (0 : unitInterval))
        (insMem A (∅ : Set unitInterval) (0 : unitInterval))).f n).hom' c) = _
  rw [show ((pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n).hom'
      (((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (1 : unitInterval))
        (insMem A (∅ : Set unitInterval) (1 : unitInterval))).f n).hom' c) =
      ((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (1 : unitInterval))
        (insMem A (∅ : Set unitInterval) (1 : unitInterval))).f n ≫
      (pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n).hom' c from rfl,
    hcomp1,
    show ((pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n).hom'
      (((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (0 : unitInterval))
        (insMem A (∅ : Set unitInterval) (0 : unitInterval))).f n).hom' c) =
      ((pairMap R A (relativeShuffleSet A (∅ : Set unitInterval)) (ins (0 : unitInterval))
        (insMem A (∅ : Set unitInterval) (0 : unitInterval))).f n ≫
      (pairMap R (relativeShuffleSet A (∅ : Set unitInterval)) B H hH).f n).hom' c from rfl,
    hcomp0]

/-- Homotopic punctured maps induce the same map on point-local homology. -/
theorem pointMap_eq_of_homotopy (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (x : X) (y : Y) (n : ℕ) (H : C(X × unitInterval, Y)) (f g : C(X, Y))
    (hf0 : ∀ z, f z = H (z, 0)) (hg1 : ∀ z, g z = H (z, 1))
    (hH : ∀ z t, z ≠ x → H (z, t) ≠ y) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) :
    pointMap R x y n f hf = pointMap R x y n g hg := by
  have hHm : Set.MapsTo H (relativeShuffleSet ({x}ᶜ : Set X) (∅ : Set unitInterval))
      ({y}ᶜ : Set Y) := by
    rintro ⟨z, t⟩ hz
    rcases hz with hz | hz
    · exact hH z t hz.1
    · exact hz.2.elim
  have hf' : H.comp (ins (0 : unitInterval)) = f := ContinuousMap.ext fun z => (hf0 z).symm
  have hg' : H.comp (ins (1 : unitInterval)) = g := ContinuousMap.ext fun z => (hg1 z).symm
  ext a
  obtain ⟨a0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set X)) n a
  have hcyc : ∀ m, ((singularPair R ({x}ᶜ : Set X)).d n m).hom'
      (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) = 0 := fun m =>
    LocalProduct.cycle_d (singularPair R ({x}ᶜ : Set X)) n m a0
  show (HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf) n).hom
      (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0) =
    (HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg) n).hom
      (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0)
  have e1 : (HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf) n).hom
      (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0) =
      ((singularPair R ({y}ᶜ : Set Y)).homologyπ n).hom
        ((HomologicalComplex.cyclesMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf) n).hom a0) :=
    congrArg (fun m => m.hom a0)
      (HomologicalComplex.homologyπ_naturality (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf) n)
  have e2 : (HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg) n).hom
      (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0) =
      ((singularPair R ({y}ᶜ : Set Y)).homologyπ n).hom
        ((HomologicalComplex.cyclesMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg) n).hom a0) :=
    congrArg (fun m => m.hom a0)
      (HomologicalComplex.homologyπ_naturality (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg) n)
  rw [e1, e2, ← sub_eq_zero, ← map_sub]
  have hs : (-1 : R) ^ (n + 1) * (-1 : R) ^ n = -1 := by
    rw [pow_succ, mul_neg_one, neg_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have key := prism_pushed (relativeShuffleLeibniz R) ({x}ᶜ : Set X) ({y}ᶜ : Set Y) H hHm n
    (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) hcyc
  refine LocalProduct.class_zero _ n _ ⟨n + 1, (-1 : R) ^ (n + 1) •
    ((pairMap R (relativeShuffleSet ({x}ᶜ : Set X) (∅ : Set unitInterval))
      ({y}ᶜ : Set Y) H hHm).f (n + 1)).hom'
      (relativeShuffle R ({x}ᶜ : Set X) (∅ : Set unitInterval) n 1
        (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) (intervalChain R)), ?_⟩
  have i1 : ((singularPair R ({y}ᶜ : Set Y)).iCycles n).hom
      ((HomologicalComplex.cyclesMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf) n).hom a0) =
      ((pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf).f n).hom'
        (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) :=
    congrArg (fun m => m.hom a0)
      (HomologicalComplex.cyclesMap_i (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf) n)
  have i2 : ((singularPair R ({y}ᶜ : Set Y)).iCycles n).hom
      ((HomologicalComplex.cyclesMap (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg) n).hom a0) =
      ((pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg).f n).hom'
        (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) :=
    congrArg (fun m => m.hom a0)
      (HomologicalComplex.cyclesMap_i (pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg) n)
  have j0 : ((pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) (H.comp (ins (0 : unitInterval)))
      (hHm.comp (insMem ({x}ᶜ : Set X) (∅ : Set unitInterval) (0 : unitInterval)))).f n).hom'
      (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) =
    ((pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f hf).f n).hom'
      (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) :=
    congrArg (fun m : singularPair R ({x}ᶜ : Set X) ⟶ singularPair R ({y}ᶜ : Set Y) =>
      (m.f n).hom' (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0))
      (pairMap_congr hf' (hHm.comp (insMem ({x}ᶜ : Set X) (∅ : Set unitInterval) (0 : unitInterval))) hf)
  have j1 : ((pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) (H.comp (ins (1 : unitInterval)))
      (hHm.comp (insMem ({x}ᶜ : Set X) (∅ : Set unitInterval) (1 : unitInterval)))).f n).hom'
      (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) =
    ((pairMap R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) g hg).f n).hom'
      (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) :=
    congrArg (fun m : singularPair R ({x}ᶜ : Set X) ⟶ singularPair R ({y}ᶜ : Set Y) =>
      (m.f n).hom' (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0))
      (pairMap_congr hg' (hHm.comp (insMem ({x}ᶜ : Set X) (∅ : Set unitInterval) (1 : unitInterval))) hg)
  rw [map_sub, i1, i2, map_smul, key, smul_smul, hs, neg_one_smul, neg_sub, j0, j1]

end Prism

/-! ### The unit for the point cross product -/

section Unit

variable {R : Type} [CommRing R] {X V : Type} [TopologicalSpace X] [TopologicalSpace V]

/-- The zero-degree chain at `v` in the pointed pair. -/
private def unitChain (R : Type) [CommRing R] {V : Type} [TopologicalSpace V] (v : V) :
    (singularPair R ({v}ᶜ : Set V)).X 0 :=
  ((singularPairProj R ({v}ᶜ : Set V)).f 0).hom' (Finsupp.single (ContinuousMap.const (stdSimplex 0) v) 1)

private theorem unitChain_d (R : Type) [CommRing R] {V : Type} [TopologicalSpace V] (v : V) :
    (ModuleCat.ofHom (LinearMap.smulRight (LinearMap.id : R →ₗ[R] R) (unitChain R v)) ≫
      (singularPair R ({v}ᶜ : Set V)).d 0 ((ComplexShape.down ℕ).next 0)) = 0 := by
  rw [(singularPair R ({v}ᶜ : Set V)).shape 0 _ (by simp only [ComplexShape.down_Rel]; omega)]
  simp

/-- The fundamental zero-cycle at `v`. -/
private def unitCycle (R : Type) [CommRing R] {V : Type} [TopologicalSpace V] (v : V) :
    (singularPair R ({v}ᶜ : Set V)).cycles 0 :=
  ((singularPair R ({v}ᶜ : Set V)).liftCycles _ ((ComplexShape.down ℕ).next 0) rfl (unitChain_d R v)).hom
    (1 : R)

private theorem unitCycle_rep (R : Type) [CommRing R] {V : Type} [TopologicalSpace V] (v : V) :
    ((singularPair R ({v}ᶜ : Set V)).iCycles 0).hom (unitCycle R v) = unitChain R v := by
  have h : ((singularPair R ({v}ᶜ : Set V)).iCycles 0).hom (unitCycle R v) = unitChain R v := by
    show ((singularPair R ({v}ᶜ : Set V)).liftCycles _ ((ComplexShape.down ℕ).next 0) rfl
        (unitChain_d R v) ≫ (singularPair R ({v}ᶜ : Set V)).iCycles 0).hom (1 : R) = unitChain R v
    rw [HomologicalComplex.liftCycles_i _ _ _ rfl (unitChain_d R v), ModuleCat.hom_ofHom,
      LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  exact h

/-- The class of the constant zero-simplex is a right unit for the point cross product. -/
theorem exists_pointCross_unit (R : Type) [CommRing R] (h : RelativeShuffleLeibniz R) {X V : Type}
    [TopologicalSpace X] [TopologicalSpace V] [Subsingleton V] (v : V) :
    ∃ ε : pointH R v 0, ∀ (x : X) (n : ℕ) (a : pointH R x n) (i : C(X, X × V))
      (_ : ∀ z, i z = (z, v)) (hi : Set.MapsTo i {x}ᶜ {(x, v)}ᶜ),
      pointCross R h x v n 0 (a ⊗ₜ[R] ε) = pointMap R x (x, v) n i hi a := by
  refine ⟨((singularPair R ({v}ᶜ : Set V)).homologyπ 0).hom (unitCycle R v),
    fun x n a i hi_eq hi => ?_⟩
  obtain ⟨a0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set X)) n a
  have key := pointCross_rep R h x v n 0 a0 (unitCycle R v)
  refine Eq.trans key ?_
  have hiS : Set.MapsTo i ({x}ᶜ : Set X) (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) :=
    fun z hz => Or.inl ⟨by rw [hi_eq z]; exact hz, Set.mem_univ _⟩
  have hchain : ((pairMap R ({x}ᶜ : Set X) (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V))
        i hiS).f n).hom' (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) =
      relativeShuffle R ({x}ᶜ : Set X) ({v}ᶜ : Set V) n 0
        (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0)
        (((singularPair R ({v}ᶜ : Set V)).iCycles 0).hom (unitCycle R v)) := by
    rw [unitCycle_rep]
    simp only [unitChain, rightShuffle_const, one_smul]
    exact congrArg (fun m : singularPair R ({x}ᶜ : Set X) ⟶
        singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) =>
        (m.f n).hom' (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0))
      (pairMap_congr (ContinuousMap.ext fun z => hi_eq z) hiS (insMem _ _ v))
  have hinj : Function.Injective ((singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
      ({v}ᶜ : Set V))).iCycles n).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hcyc : LocalProduct.shuffleCycle R ({x}ᶜ : Set X) ({v}ᶜ : Set V) n 0 h a0 (unitCycle R v) =
      HomologicalComplex.cyclesMap (pairMap R ({x}ᶜ : Set X)
        (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS) n a0 := by
    apply hinj
    show ((singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V))).iCycles (n + 0)).hom
        (LocalProduct.shuffleCycle R ({x}ᶜ : Set X) ({v}ᶜ : Set V) n 0 h a0 (unitCycle R v)) = _
    have h1 := LocalProduct.shuffleCycle_rep R ({x}ᶜ : Set X) ({v}ᶜ : Set V) n 0 h a0 (unitCycle R v)
    have h2 : ((singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V))).iCycles n).hom
        ((HomologicalComplex.cyclesMap (pairMap R ({x}ᶜ : Set X)
          (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS) n).hom a0) =
      ((pairMap R ({x}ᶜ : Set X) (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS).f n).hom'
        (((singularPair R ({x}ᶜ : Set X)).iCycles n).hom a0) :=
      congrArg (fun m => m.hom a0) (HomologicalComplex.cyclesMap_i (pairMap R ({x}ᶜ : Set X)
        (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS) n)
    rw [h1, h2]
    exact hchain.symm
  rw [hcyc]
  have hψ : ((singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V))).homologyπ (n + 0)).hom
      (HomologicalComplex.cyclesMap (pairMap R ({x}ᶜ : Set X)
        (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS) n a0) =
      (HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X)
        (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS) n).hom
        (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0) :=
    (congrArg (fun m => m.hom a0) (HomologicalComplex.homologyπ_naturality (pairMap R ({x}ᶜ : Set X)
      (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS) n)).symm
  have hcast := homologyMap_cast R (rfl : ({x}ᶜ : Set X) = ({x}ᶜ : Set X))
    (pointShuffleSet x v) i hiS hi (n + 0) (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0)
  have hcast' : (HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X) ({(x, v)}ᶜ : Set (X × V))
      i hi) n).hom (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0) =
      relCast R (congrArg (fun S => (singularPair R S).homology (n + 0)) (pointShuffleSet x v))
        ((HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X)
          (relativeShuffleSet ({x}ᶜ : Set X) ({v}ᶜ : Set V)) i hiS) n).hom
          (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0)) := by
    rw [show relCast R (congrArg (fun S => (singularPair R S).homology (n + 0)) rfl)
        (((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0) =
        ((singularPair R ({x}ᶜ : Set X)).homologyπ n).hom a0 from rfl] at hcast
    exact hcast
  rw [hψ, ← hcast']
  rfl

end Unit

end

end ImplicitAtlas.Full.HA.Impl.PointHomotopy
