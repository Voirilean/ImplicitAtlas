import ImplicitAtlas.Impl.Full.VA.ExteriorDualLine.Basic
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.PathSign

/-!
Graded commutativity of the relative shuffle product (Pardon, arXiv:1309.2370v6,
Remark 4.2.2): exchanging the two factors corresponds to transposing the lattice paths, and
`inv π + inv πᵀ = p q`.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The transposed lattice path: exchange the two coordinates. -/
def transposePath {p q : ℕ} (π : LatticePath p q) : LatticePath q p where
  pos k := ((π.pos (Fin.cast (by omega) k)).2, (π.pos (Fin.cast (by omega) k)).1)
  start := by
    have h : Fin.cast (show q + p + 1 = p + q + 1 by omega) 0 = 0 := by
      apply Fin.ext; simp
    change ((π.pos (Fin.cast (show q + p + 1 = p + q + 1 by omega) 0)).2,
      (π.pos (Fin.cast (show q + p + 1 = p + q + 1 by omega) 0)).1) = (0, 0)
    rw [h, π.start]
  stop := by
    have h : Fin.cast (show q + p + 1 = p + q + 1 by omega) (Fin.last (q + p)) =
        Fin.last (p + q) := by
      apply Fin.ext; simp [Nat.add_comm]
    change ((π.pos (Fin.cast (show q + p + 1 = p + q + 1 by omega) (Fin.last (q + p)))).2,
      (π.pos (Fin.cast (show q + p + 1 = p + q + 1 by omega) (Fin.last (q + p)))).1) =
        (Fin.last q, Fin.last p)
    rw [h, π.stop]
  step k := by
    have h1 : Fin.cast (show q + p + 1 = p + q + 1 by omega) k.castSucc =
        (Fin.cast (Nat.add_comm q p) k).castSucc := by apply Fin.ext; simp
    have h2 : Fin.cast (show q + p + 1 = p + q + 1 by omega) k.succ =
        (Fin.cast (Nat.add_comm q p) k).succ := by apply Fin.ext; simp
    dsimp only
    rw [h1, h2]
    rcases π.step (Fin.cast (Nat.add_comm q p) k) with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr ⟨b, a⟩
    · exact Or.inl ⟨b, a⟩

theorem transposePath_transposePath {p q : ℕ} (π : LatticePath p q) :
    transposePath (transposePath π) = π :=
  ImplicitAtlas.Full.HA.GenericShuffle.latticePath_ext fun _ => rfl

/-- Transposition is a bijection of lattice paths. -/
def transposeEquiv (p q : ℕ) : LatticePath p q ≃ LatticePath q p where
  toFun := transposePath
  invFun := transposePath
  left_inv := transposePath_transposePath
  right_inv := transposePath_transposePath

/-- The two inversion counts are complementary. -/
theorem invCount_transpose {p q : ℕ} (π : LatticePath p q) :
    (transposePath π).invCount + π.invCount = p * q := by
  have h := ImplicitAtlas.Full.VA.latticePath_invCount_add_coinv π
  have e : (transposePath π).invCount = ∑ k : Fin (p + q),
      if (π.pos k.succ).1.val = (π.pos k.castSucc).1.val + 1
      then (π.pos k.castSucc).2.val else 0 := by
    unfold LatticePath.invCount
    exact Fintype.sum_equiv (finCongr (Nat.add_comm q p)) _ _ fun _ => rfl
  omega

theorem stdSimplex_cast_val {m n : ℕ} (h : m = n) (u : HA.stdSimplex m) (k : Fin (n + 1)) :
    (cast (congrArg HA.stdSimplex h) u).val k = u.val (Fin.cast (by rw [h]; rfl) k) := by
  subst h
  rfl

theorem pathSimplex_transpose {p q : ℕ} (π : LatticePath p q) (h : q + p = p + q)
    (u : HA.stdSimplex (q + p)) :
    pathSimplex (transposePath π) u =
      Prod.swap (pathSimplex π (cast (congrArg HA.stdSimplex h) u)) := by
  have key : ∀ {r : ℕ} (w : Fin (p + q + 1) → Fin (r + 1)) (i : Fin (r + 1)),
      pathBary (transposePath π) (fun k => w (Fin.cast (by omega) k)) i u =
        pathBary π w i (cast (congrArg HA.stdSimplex h) u) := by
    intro r w i
    unfold pathBary
    refine Fintype.sum_equiv (finCongr (show q + p + 1 = p + q + 1 by omega)) _ _ fun k => ?_
    rw [stdSimplex_cast_val h]
    rfl
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
  · exact key (fun k => (π.pos k).2) i
  · exact key (fun k => (π.pos k).1) i

theorem shuffleSimplex_transpose {p q : ℕ} (π : LatticePath p q)
    (σ : C(HA.stdSimplex p, X)) (τ : C(HA.stdSimplex q, Y)) (h : q + p = p + q)
    (u : HA.stdSimplex (q + p)) :
    shuffleSimplex (transposePath π) τ σ u =
      Prod.swap (shuffleSimplex π σ τ (cast (congrArg HA.stdSimplex h) u)) := by
  change (τ (pathSimplex (transposePath π) u).1, σ (pathSimplex (transposePath π) u).2) = _
  rw [pathSimplex_transpose π h u]
  rfl

/-- The exchange of the factors as a continuous map. -/
def swapC (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : C(X × Y, Y × X) :=
  ⟨Prod.swap, continuous_prod_mk.mpr ⟨continuous_snd, continuous_fst⟩⟩

theorem relCast_proj_single (A : Set X) {m n : ℕ} (h : m = n)
    (ρ : C(HA.stdSimplex m, X)) (ρ' : C(HA.stdSimplex n, X))
    (hρ : ∀ u : HA.stdSimplex m, ρ u = ρ' (cast (congrArg HA.stdSimplex h) u)) (c : R) :
    relCast R (congrArg (singularPair R A).X h)
        (((singularPairProj R A).f m).hom' (Finsupp.single ρ c)) =
      ((singularPairProj R A).f n).hom' (Finsupp.single ρ' c) := by
  subst h
  have e : ρ = ρ' := ContinuousMap.ext hρ
  subst e
  rfl

/-- A chain map commutes with a change of degree along an equality. -/
theorem chainMap_relCast {A B : ChainComplex (ModuleCat.{0} R) ℕ} (F : A ⟶ B) {m n : ℕ}
    (h : m = n) (x : A.X m) :
    (F.f n).hom' (relCast R (congrArg A.X h) x) =
      relCast R (congrArg B.X h) ((F.f m).hom' x) := by
  subst h
  rfl

/-- **Graded commutativity** of the relative shuffle product. -/
theorem sh_swap (A : Set X) (B : Set Y) (p q n : ℕ) (h₁ : p + q = n) (h₂ : q + p = n)
    (a : (singularPair R A).X p) (b : (singularPair R B).X q) :
    ((pairMap R _ _ (swapC X Y) (relativeShuffleSet_swap A B)).f n).hom'
        (relCast R (congrArg (singularPair R (relativeShuffleSet A B)).X h₁)
          (relativeShuffle R A B p q a b)) =
      (-1 : R) ^ (p * q) • relCast R (congrArg (singularPair R (relativeShuffleSet B A)).X h₂)
        (relativeShuffle R B A q p b a) := by
  subst h₁
  change ((pairMap R _ _ (swapC X Y) (relativeShuffleSet_swap A B)).f (p + q)).hom'
      (relativeShuffle R A B p q a b) = _
  refine ImplicitAtlas.Full.VA.ExteriorDual.chain_induction R A p
    (P := fun a => ((pairMap R _ _ (swapC X Y) (relativeShuffleSet_swap A B)).f (p + q)).hom'
        (relativeShuffle R A B p q a b) =
      (-1 : R) ^ (p * q) • relCast R (congrArg (singularPair R (relativeShuffleSet B A)).X h₂)
        (relativeShuffle R B A q p b a)) a ?_ ?_ ?_
  · simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
  intro σ r
  refine ImplicitAtlas.Full.VA.ExteriorDual.chain_induction R B q
    (P := fun b => ((pairMap R _ _ (swapC X Y) (relativeShuffleSet_swap A B)).f (p + q)).hom'
        (relativeShuffle R A B p q (((singularPairProj R A).f p).hom' (Finsupp.single σ r)) b) =
      (-1 : R) ^ (p * q) • relCast R (congrArg (singularPair R (relativeShuffleSet B A)).X h₂)
        (relativeShuffle R B A q p b (((singularPairProj R A).f p).hom' (Finsupp.single σ r))))
    b ?_ ?_ ?_
  · simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
  intro τ s
  rw [relativeShuffle_apply_single, relativeShuffle_apply_single, map_sum, map_sum,
    Finset.smul_sum, ← Equiv.sum_comp (transposeEquiv p q)]
  refine Finset.sum_congr rfl fun π _ => ?_
  change _ = (-1 : R) ^ (p * q) • relCast R
      (congrArg (singularPair R (relativeShuffleSet B A)).X h₂)
      (((singularPairProj R (relativeShuffleSet B A)).f (q + p)).hom'
        (Finsupp.single (shuffleSimplex (transposePath π) τ σ)
          (s * r * (-1) ^ (q * p + (transposePath π).invCount))))
  rw [ImplicitAtlas.Full.VA.ExteriorDual.map_generator,
    relCast_proj_single R _ h₂ (shuffleSimplex (transposePath π) τ σ)
      ((swapC X Y).comp (shuffleSimplex π σ τ))
      (fun u => shuffleSimplex_transpose π σ τ h₂ u), ← map_smul, Finsupp.smul_single,
    smul_eq_mul]
  have e : (-1 : R) ^ (q * p + (transposePath π).invCount) = (-1) ^ π.invCount := by
    have h := invCount_transpose π
    rw [show q * p + (transposePath π).invCount =
        π.invCount + 2 * (transposePath π).invCount by rw [Nat.mul_comm q p]; omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [e, pow_add]
  congr 2
  ring

end ImplicitAtlas.Full.FA.CycleProduct
end
