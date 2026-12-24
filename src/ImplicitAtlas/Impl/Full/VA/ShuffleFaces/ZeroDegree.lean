import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality

/-! Pardon, Remark 4.2.2. A point factor gives a single positively
oriented simplex. Its insertion is induced by a map of pairs. -/
open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

namespace ZeroDegree

private theorem rank {p q : ℕ} (π : LatticePath p q) (k : Fin (p + q + 1)) :
    (π.pos k).1.val + (π.pos k).2.val = k.val := by
  induction k using Fin.induction with
  | zero => simp [π.start]
  | succ k ih =>
    rw [Fin.val_succ]
    change _ + _ = k.val at ih
    rcases π.step k with h | h <;> omega

private def vertical (n : ℕ) : LatticePath 0 n where
  pos k := (0, ⟨k.val, by omega⟩)
  start := rfl
  stop := Prod.ext rfl (Fin.ext (Nat.zero_add n))
  step _ := Or.inr ⟨rfl, rfl⟩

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

private instance uniqueV (n : ℕ) : Unique (LatticePath 0 n) where
  default := vertical n
  uniq π := by
    apply path_ext
    intro k
    refine Prod.ext (Fin.ext (by omega)) (Fin.ext ?_)
    change (π.pos k).2.val = k.val
    have h := rank π k
    omega

private instance uniqueH (n : ℕ) : Unique (LatticePath n 0) where
  default := horizontal n
  uniq π := by
    apply path_ext
    intro k
    refine Prod.ext (Fin.ext ?_) (Fin.ext (by omega))
    change (π.pos k).1.val = k.val
    have h := rank π k
    omega

private def vertex : HA.stdSimplex 0 := ⟨fun _ => 1, by change (∑ _ : Fin 1, (1 : NNReal)) = 1; simp⟩

private theorem point (x : HA.stdSimplex 0) : x = vertex := by
  apply Subtype.ext
  funext i
  have h : (∑ j : Fin 1, x.val j) = 1 := x.2
  change Fin 1 at i
  rw [Subsingleton.elim i 0]
  simpa [vertex] using h

private def shift {m n : ℕ} (h : m = n) (u : HA.stdSimplex m) : HA.stdSimplex n :=
  h ▸ u

private theorem bary {m n : ℕ} (h : m = n) (u : HA.stdSimplex m) (i : Fin (n+1)) :
    (∑ k : Fin (m+1), u.val k * (if (⟨k.val, by omega⟩ : Fin (n+1)) = i then 1 else 0)) =
      (shift h u).val i := by
  subst n
  simp [shift]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def left (σ : C(HA.stdSimplex 0, X)) : C(Y, X × Y) :=
  ⟨fun y => (σ vertex, y), continuous_prod_mk.mpr ⟨continuous_const, continuous_id⟩⟩

private def right (τ : C(HA.stdSimplex 0, Y)) : C(X, X × Y) :=
  ⟨fun x => (x, τ vertex), continuous_prod_mk.mpr ⟨continuous_id, continuous_const⟩⟩

private theorem leftEval (n : ℕ) (σ : C(HA.stdSimplex 0, X)) (τ : C(HA.stdSimplex n, Y))
    (u : HA.stdSimplex (0+n)) :
    shuffleSimplex (vertical n) σ τ u = left σ (τ (shift (Nat.zero_add n) u)) := by
  refine Prod.ext (congrArg σ (point _)) (congrArg τ ?_)
  apply Subtype.ext
  funext i
  exact bary (Nat.zero_add n) u i

private theorem rightEval (n : ℕ) (σ : C(HA.stdSimplex n, X)) (τ : C(HA.stdSimplex 0, Y))
    (u : HA.stdSimplex n) :
    shuffleSimplex (horizontal n) σ τ u = right τ (σ u) := by
  refine Prod.ext (congrArg σ ?_) (congrArg τ (point _))
  apply Subtype.ext
  funext i
  exact bary (m := n) rfl u i

variable (R : Type) [CommRing R]

private theorem onGenerators (A : Set X) (p : ℕ) {P : (singularPair R A).X p → Prop}
    (x : (singularPair R A).X p) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u + v))
    (hs : ∀ (σ : C(HA.stdSimplex p, X)) (a : R),
      P (((singularPairProj R A).f p).hom' (Finsupp.single σ a))) : P x := by
  obtain ⟨w, rfl⟩ := singularPairProj_surjective R A p x
  refine Finsupp.induction_linear (p := fun c : singularChain R X p =>
    P (((singularPairProj R A).f p).hom' c)) w ?_ ?_ hs
  · dsimp only
    rwa [map_zero]
  · intro u v hu hv
    rw [map_add]
    exact ha _ _ hu hv

private theorem transportSingle (A : Set X) {m n : ℕ} (h : m = n)
    (σ : C(HA.stdSimplex m, X)) (τ : C(HA.stdSimplex n, X))
    (e : ∀ u, σ u = τ (shift h u)) (r : R) :
    ((singularPairProj R A).f m).hom' (Finsupp.single σ r) =
    relCast R (congrArg (singularPair R A).X h.symm)
      (((singularPairProj R A).f n).hom' (Finsupp.single τ r)) := by
  subst n
  have eq : σ = τ := ContinuousMap.ext e
  subst τ
  rfl

private theorem leftMem (A : Set X) (B : Set Y) (σ : C(HA.stdSimplex 0, X)) :
    Set.MapsTo (left σ) B (relativeShuffleSet A B) :=
  fun _ hb => Or.inr ⟨Set.mem_univ _, hb⟩

private theorem rightMem (A : Set X) (B : Set Y) (τ : C(HA.stdSimplex 0, Y)) :
    Set.MapsTo (right τ) A (relativeShuffleSet A B) :=
  fun _ ha => Or.inl ⟨ha, Set.mem_univ _⟩

private theorem leftShuffle (A : Set X) (B : Set Y) (n : ℕ)
    (σ : C(HA.stdSimplex 0, X)) (r : R) (b : (singularPair R B).X n) :
    relativeShuffle R A B 0 n (((singularPairProj R A).f 0).hom' (Finsupp.single σ r)) b =
    relCast R (congrArg (singularPair R (relativeShuffleSet A B)).X (Nat.zero_add n).symm)
      (r • ((pairMap R B _ (left σ) (leftMem A B σ)).f n).hom' b) := by
  induction b using onGenerators R B n
  · simp
  · rename_i u v hu hv
    simp only [map_add, smul_add, hu, hv]
  · rename_i τ s
    have inv : (vertical n).invCount = 0 := by simp [LatticePath.invCount, vertical]
    rw [relativeShuffle_apply_single, Fintype.sum_unique, adjoin_pairMap_f,
      adjoin_relativeChainMap_single, ← map_smul, Finsupp.smul_single]
    simp only [show (default : LatticePath 0 n) = vertical n from rfl, Nat.zero_mul, Nat.mul_zero, zero_add, inv, pow_zero, mul_one, smul_eq_mul]
    exact transportSingle R _ (Nat.zero_add n) _ _ (leftEval n σ τ) _

private theorem rightShuffle (A : Set X) (B : Set Y) (n : ℕ)
    (τ : C(HA.stdSimplex 0, Y)) (s : R) (a : (singularPair R A).X n) :
    relativeShuffle R A B n 0 a (((singularPairProj R B).f 0).hom' (Finsupp.single τ s)) =
    s • ((pairMap R A _ (right τ) (rightMem A B τ)).f n).hom' a := by
  induction a using onGenerators R A n
  · simp
  · rename_i u v hu hv
    simp only [map_add, LinearMap.add_apply, smul_add, hu, hv]
  · rename_i σ r
    have inv : (horizontal n).invCount = 0 := by simp [LatticePath.invCount, horizontal]
    have e : shuffleSimplex (horizontal n) σ τ = (right τ).comp σ :=
      ContinuousMap.ext (rightEval n σ τ)
    rw [relativeShuffle_apply_single, Fintype.sum_unique, adjoin_pairMap_f,
      adjoin_relativeChainMap_single, ← map_smul, Finsupp.smul_single]
    simp only [show (default : LatticePath n 0) = horizontal n from rfl, Nat.zero_mul, Nat.mul_zero, zero_add, inv, pow_zero, mul_one,
      smul_eq_mul, mul_comm r s, e]
    rfl


private theorem castBoundary (K : ChainComplex (ModuleCat.{0} R) ℕ)
    {i j m n : ℕ} (hi : i = m) (hj : j = n) (x : K.X i) :
    (K.d m n).hom' (relCast R (congrArg K.X hi) x) =
      relCast R (congrArg K.X hj) ((K.d i j).hom' x) := by
  subst m n
  rfl

private theorem pushBoundary {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (i j : ℕ) (x : K.X i) :
    (L.d i j).hom' ((f.f i).hom' x) = (f.f j).hom' ((K.d i j).hom' x) :=
  CategoryTheory.congr_fun (f.comm i j) x

end ZeroDegree
open ZeroDegree

/-- With a point factor only the positive-degree boundary contributes. -/
theorem shuffle_zero_faces (R : Type) [CommRing R] :
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
    (∀ (q : ℕ) (a : ↑((HA.singularPair R A).X 0)) (b : ↑((HA.singularPair R B).X (q + 1))),
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (0 + (q + 1)) (0 + q)).hom'
          ((((-1 : R) ^ ((0 : ℕ) * (q + 1))) • HA.relativeShuffle R A B 0 (q + 1)) a b)
        = (((-1 : R) ^ ((0 : ℕ) * q)) • HA.relativeShuffle R A B 0 q) a (((HA.singularPair R B).d (q + 1) q).hom' b))
    ∧ (∀ (p : ℕ) (a : ↑((HA.singularPair R A).X (p + 1))) (b : ↑((HA.singularPair R B).X 0)),
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (p + 1 + 0) p).hom'
          ((((-1 : R) ^ (((p + 1) : ℕ) * 0)) • HA.relativeShuffle R A B (p + 1) 0) a b)
        = HA.relCast R (congrArg (HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (Nat.add_zero p))
            ((((-1 : R) ^ ((p : ℕ) * 0)) • HA.relativeShuffle R A B p 0) (((HA.singularPair R A).d (p + 1) p).hom' a) b)) := by
  intro X Y _ _ A B
  simp only [Nat.zero_mul, Nat.mul_zero, pow_zero, one_smul]
  constructor
  · intro q a b
    induction a using onGenerators R A 0
    · simp
    · rename_i u v hu hv
      simp only [map_add, LinearMap.add_apply, hu, hv]
    · rename_i σ r
      rw [leftShuffle, leftShuffle, castBoundary R _ (Nat.zero_add (q+1)).symm
        (Nat.zero_add q).symm, map_smul, pushBoundary]
  · intro p a b
    induction b using onGenerators R B 0
    · simp
    · rename_i u v hu hv
      simp only [map_add, hu, hv]
    · rename_i τ s
      rw [rightShuffle, rightShuffle, map_smul, pushBoundary]
      rfl

end ImplicitAtlas.Full.VA
end
