import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-! # Homotopy invariance of singular chains

The prism operator of `HA.Impl.PointHomotopy` (Hatcher, Theorem 2.10), restated for arbitrary
pairs and then for absolute singular chains. The preparatory lemmas are private there, so they
are repeated here. -/
open CategoryTheory HomologicalComplex
open scoped TensorProduct
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.StandardShuffleRegression
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision

namespace ImplicitAtlas.Impl.Full.XP.Completion.PairVanish

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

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

end Prism

section Chains

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cycle condition for a singular chain; every `0`-chain is a cycle. -/
def IsCyc : (n : ℕ) → singularChain R X n → Prop
  | 0, _ => True
  | k+1, c => bd R k c = 0

theorem supp_empty_eq (n : ℕ) (c : singularChain R X n) (hc : c ∈ supp R (∅ : Set X) n) :
    c = 0 := by
  have h : supp R (∅ : Set X) n ≤ ⊥ := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    exact absurd (hσ ⟨vtx n 0, rfl⟩) (Set.not_mem_empty _)
  exact (Submodule.mem_bot R).mp (h hc)

theorem proj_empty_injective (n : ℕ) :
    Function.Injective (fun c : singularChain R X n =>
      (singularPairProj R (∅ : Set X)).f n c) := by
  intro a b h
  have h' : (singularPairProj R (∅ : Set X)).f n (a - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (supp_empty_eq R n _ ((proj_eq_zero R _ n _).mp h'))

theorem pair_push (f : C(X, Y)) (hf : Set.MapsTo f (∅ : Set X) (∅ : Set Y)) (n : ℕ)
    (c : singularChain R X n) :
    (pairMap R (∅ : Set X) (∅ : Set Y) f hf).f n ((singularPairProj R (∅ : Set X)).f n c) =
      (singularPairProj R (∅ : Set Y)).f n (push R n f c) :=
  congrArg (fun m : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R (∅ : Set Y) =>
    m.f n c) (pairMap_proj R (∅ : Set X) (∅ : Set Y) f hf)

/-- Homotopic maps send a cycle to homologous cycles. -/
theorem chain_homotopy (H : C(X × unitInterval, Y)) (f0 f1 : C(X, Y))
    (h0 : ∀ x, f0 x = H (x, 0)) (h1 : ∀ x, f1 x = H (x, 1)) (n : ℕ)
    (c : singularChain R X n) (hc : IsCyc R n c) :
    ∃ t : singularChain R Y (n+1), push R n f1 c = push R n f0 c + bd R n t := by
  have hH : Set.MapsTo H (relativeShuffleSet (∅ : Set X) (∅ : Set unitInterval))
      (∅ : Set Y) := by
    rintro ⟨x, t⟩ h
    rcases h with h | h
    · exact h.1.elim
    · exact h.2.elim
  have e0 : H.comp (ins (0 : unitInterval)) = f0 := ContinuousMap.ext fun x => (h0 x).symm
  have e1 : H.comp (ins (1 : unitInterval)) = f1 := ContinuousMap.ext fun x => (h1 x).symm
  let c' := (singularPairProj R (∅ : Set X)).f n c
  have hc' : ∀ m, ((singularPair R (∅ : Set X)).d n m).hom' c' = 0 := by
    intro m
    by_cases hm : m + 1 = n
    · subst hm
      change (singularPair R (∅ : Set X)).d (m+1) m
        ((singularPairProj R (∅ : Set X)).f (m+1) c) = 0
      rw [proj_d]
      change bd R m c = 0 at hc
      rw [hc, map_zero]
    · rw [(singularPair R (∅ : Set X)).shape n m hm]
      rfl
  have key := prism_pushed (relativeShuffleLeibniz R) (∅ : Set X) (∅ : Set Y) H hH n c' hc'
  obtain ⟨t0, ht0⟩ := proj_surjective R (∅ : Set Y) (n+1)
    (((pairMap R (relativeShuffleSet (∅ : Set X) (∅ : Set unitInterval)) (∅ : Set Y) H hH).f
      (n + 1)).hom' (relativeShuffle R (∅ : Set X) (∅ : Set unitInterval) n 1 c'
        (intervalChain R)))
  have hA : ∀ (f : C(X, Y)) (hf : Set.MapsTo f (∅ : Set X) (∅ : Set Y))
      (g : C(X, Y)), f = g →
      ((pairMap R (∅ : Set X) (∅ : Set Y) f hf).f n).hom' c' =
        (singularPairProj R (∅ : Set Y)).f n (push R n g c) := by
    intro f hf g h
    subst h
    exact pair_push R f hf n c
  rw [← ht0] at key
  rw [hA _ _ f1 e1, hA _ _ f0 e0] at key
  change (singularPair R (∅ : Set Y)).d (n+1) n ((singularPairProj R (∅ : Set Y)).f (n+1) t0) =
    _ at key
  rw [proj_d, ← map_sub, ← map_smul] at key
  have h := proj_empty_injective R n key
  refine ⟨(-1 : R) ^ n • t0, ?_⟩
  have hs : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [map_smul, h, smul_smul, hs, one_smul]
  abel

end Chains

end

end ImplicitAtlas.Impl.Full.XP.Completion.PairVanish
