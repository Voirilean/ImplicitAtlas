import ImplicitAtlas.Impl.Full.EQ.MFLocalPushStep.Order

/-!
# Order-independence of `stepCanonical`

If two `LinearOrder`s agree on `<`, or if all `PairChain`s over `Y` are `2`-torsion (`z = -z`),
then `relabelPair`, `crossAll`, and `stepCanonical` produce the exact same linear map.
-/

noncomputable section
open scoped Classical TensorProduct DirectSum

namespace ImplicitAtlas.Full.EQ.MFLocalPushStep

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

private theorem relabelPair_order_indep {I I' A A' X V R : Type} [TopologicalSpace X]
    [TopologicalSpace V] [CommRing R] {Y : MFSet I} {Y' : MFSet I'} {T : Set X} {U : Set V}
    {F F' : ObsSpace} {New : Type} [Fintype New]
    (κ : StepData R Y Y' A A' X V T U F F' New)
    (oA1 oA2 : LinearOrder A) (oA'1 oA'2 : LinearOrder A')
    (hA : (∀ a b : A, @LT.lt A oA1.toLT a b ↔ @LT.lt A oA2.toLT a b) ∨
      ∀ {B W : Type} [TopologicalSpace W] {S : Set W} {n : ℕ}
        (z : PairChain R Y B W S n), z = -z)
    (hA' : (∀ a b : A', @LT.lt A' oA'1.toLT a b ↔ @LT.lt A' oA'2.toLT a b) ∨
      ∀ {B W : Type} [TopologicalSpace W] {S : Set W} {n : ℕ}
        (z : PairChain R Y B W S n), z = -z)
    (n : ℕ) :
    @StepData.relabelPair R _ I I' Y Y' A A' X V _ _ T U F F' New _ κ oA1 oA'1 n =
      @StepData.relabelPair R _ I I' Y Y' A A' X V _ _ T U F F' New _ κ oA2 oA'2 n := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r q =>
    obtain ⟨c, rfl⟩ := (augmentedSubspaceChains Y A T n).mkQ_surjective q
    induction c using DirectSum.induction_on with
    | H_zero => simp
    | H_plus x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | H_basic gen o =>
      have h1 : ∀ (o1 : LinearOrder A) (o2 : LinearOrder A'),
          @StepData.relabelPair R _ I I' Y Y' A A' X V _ _ T U F F' New _ κ o1 o2 n
            (r ⊗ₜ[ℤ] (augmentedSubspaceChains Y A T n).mkQ
              (DirectSum.of (fun g => AugmentedOr Y A X g.1) gen o)) =
          (@koszulSign A A' o1 o2 κ.e gen.1.k) •
            (r ⊗ₜ[ℤ] (augmentedSubspaceChains Y A' T n).mkQ
              (augGen n (relG κ.e gen.1) o)) := by
        intro o1 o2
        letI := o1; letI := o2
        have haug : DirectSum.of (fun g => AugmentedOr Y A X g.1) gen o = augGen n gen.1 o :=
          (augGen_of_degree gen.2 o).symm
        rw [haug]
        dsimp only [StepData.relabelPair]
        rw [Submodule.mkQ_apply, pairLift_tmul, relabel_augGen,
          ← Submodule.mkQ_apply, map_smul, TensorProduct.tmul_smul]
      rw [h1 oA1 oA'1, h1 oA2 oA'2]
      rcases hA with hA_eq | h2
      · rcases hA' with hA'_eq | h2
        · congr 1
          unfold koszulSign koszul invForm
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [hA_eq, hA'_eq]
        · unfold koszulSign
          rw [neg_one_pow_smul_self h2, neg_one_pow_smul_self h2]
      · unfold koszulSign
        rw [neg_one_pow_smul_self h2, neg_one_pow_smul_self h2]

private theorem crossSimplex_order_indep {I A' W R : Type} [TopologicalSpace W] [CommRing R]
    {Y : MFSet I} (o1 o2 : LinearOrder A')
    (hA' : (∀ a b : A', @LT.lt A' o1.toLT a b ↔ @LT.lt A' o2.toLT a b) ∨
      ∀ {B U : Type} [TopologicalSpace U] {S : Set U} {n : ℕ}
        (z : PairChain R Y B U S n), z = -z)
    (a : A') (E : ObsSpace) (SW : Set W) (d : ℕ) (σ : C(HA.SmallChains.Pt E.dim, E.V)) :
    @crossSimplex R _ I Y A' W o1 _ a E SW d σ =
      @crossSimplex R _ I Y A' W o2 _ a E SW d σ := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r q =>
    obtain ⟨c, rfl⟩ := (augmentedSubspaceChains Y A' SW d).mkQ_surjective q
    induction c using DirectSum.induction_on with
    | H_zero => simp
    | H_plus x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | H_basic gen o =>
      have hc1 : ∀ (ord : LinearOrder A'),
          @crossSimplex R _ I Y A' W ord _ a E SW d σ
            (r ⊗ₜ[ℤ] (augmentedSubspaceChains Y A' SW d).mkQ
              (DirectSum.of (fun g => AugmentedOr Y A' W g.1) gen o)) =
          (@crossSign A' ord gen.1.k a E.dim) •
            (r ⊗ₜ[ℤ] (augmentedSubspaceChains Y A' (crossSub SW E) (d + E.dim)).mkQ
              (plug a (d + E.dim) gen.1 rfl
                (ezChain (gen.1.k a) E.dim (HA.SmallChains.single ℤ σ 1)) o)) := by
        intro ord
        letI := ord
        have haug : DirectSum.of (fun g => AugmentedOr Y A' W g.1) gen o = augGen d gen.1 o :=
          (augGen_of_degree gen.2 o).symm
        rw [haug]
        dsimp only [crossSimplex]
        rw [Submodule.mkQ_apply, pairLift_tmul, augmentedCross_augGen _ _ _ _ gen.1 gen.2 o,
          crossGen_eq a (d + E.dim) gen.1 rfl, LinearMap.smul_apply,
          ← Submodule.mkQ_apply, map_smul, TensorProduct.tmul_smul]
      rw [hc1 o1, hc1 o2]
      rcases hA' with hA'_eq | h2
      · congr 1
        unfold crossSign atLeast
        congr 2
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hle1 : @LE.le A' o1.toLE a c ↔ ¬ @LT.lt A' o1.toLT c a := by
          letI := o1; exact not_lt.symm
        have hle2 : @LE.le A' o2.toLE a c ↔ ¬ @LT.lt A' o2.toLT c a := by
          letI := o2; exact not_lt.symm
        have hle : @LE.le A' o1.toLE a c ↔ @LE.le A' o2.toLE a c := by
          rw [hle1, hle2, hA'_eq]
        by_cases hc : @LE.le A' o1.toLE a c
        · rw [if_pos hc, if_pos (hle.mp hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hle.mpr h))]
      · unfold crossSign
        rw [neg_one_pow_smul_self h2, neg_one_pow_smul_self h2]

private theorem crossAll_order_indep {I A' R : Type} [CommRing R] {Y : MFSet I}
    (o1 o2 : LinearOrder A')
    (hA' : (∀ a b : A', @LT.lt A' o1.toLT a b ↔ @LT.lt A' o2.toLT a b) ∨
      ∀ {B U : Type} [TopologicalSpace U] {S : Set U} {n : ℕ}
        (z : PairChain R Y B U S n), z = -z) :
    ∀ (m : ℕ) (s : Fin m → Seed R A') (W : TopCat.{0}) (SW : Set W)
      (G : ObsSpace) (d : ℕ),
      @crossAll R _ A' o1 I Y m s W SW G d = @crossAll R _ A' o2 I Y m s W SW G d
  | 0, _, _, _, _, _ => rfl
  | m + 1, s, W, SW, G, d => by
    dsimp only [crossAll]
    rw [crossAll_order_indep o1 o2 hA' m]
    congr 1
    have hcr : ∀ (τ : (HA.singularPair R ({0}ᶜ : Set (s 0).obs.V)).X (s 0).obs.dim),
        @crossRel R _ I Y A' W o1 _ (s 0).idx (s 0).obs SW d τ =
          @crossRel R _ I Y A' W o2 _ (s 0).idx (s 0).obs SW d τ := by
      intro τ
      obtain ⟨σc, rfl⟩ := HA.singularPairProj_surjective R ({0}ᶜ : Set (s 0).obs.V) (s 0).obs.dim τ
      erw [@crossRel_proj R _ I Y A' W o1, @crossRel_proj R _ I Y A' W o2]
      unfold crossChain
      refine congrArg (fun f => Finsupp.linearCombination R f σc) (funext fun σ => ?_)
      exact crossSimplex_order_indep o1 o2 hA' (s 0).idx (s 0).obs SW d σ
    apply LinearMap.ext
    intro z
    induction (s 0).val using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, LinearMap.add_apply, hx, hy]
    | tmul τ u =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul c l =>
        rw [@step_tmul R _ I Y A' W o1, @step_tmul R _ I Y A' W o2, hcr τ]

/-- If two `LinearOrder`s have the same `<` relation, or all `PairChain`s over `Y` are `2`-torsion,
then `stepCanonical` gives the exact same linear map. -/
theorem stepCanonical_order_indep {I I' A A' X V R : Type} [TopologicalSpace X]
    [TopologicalSpace V] [CommRing R] {Y : MFSet I} {Y' : MFSet I'} {T : Set X} {U : Set V}
    {F F' : ObsSpace} {New : Type} [Fintype New]
    (κ : StepData R Y Y' A A' X V T U F F' New)
    (oA1 oA2 : LinearOrder A) (oA'1 oA'2 : LinearOrder A')
    (hA : (∀ a b : A, @LT.lt A oA1.toLT a b ↔ @LT.lt A oA2.toLT a b) ∨
      ∀ {B W : Type} [TopologicalSpace W] {S : Set W} {n : ℕ}
        (z : PairChain R Y B W S n), z = -z)
    (hA' : (∀ a b : A', @LT.lt A' oA'1.toLT a b ↔ @LT.lt A' oA'2.toLT a b) ∨
      ∀ {B W : Type} [TopologicalSpace W] {S : Set W} {n : ℕ}
        (z : PairChain R Y B W S n), z = -z)
    {k : ℕ} (en : Fin k ≃ New) (n : ℕ) :
    stepCanonical κ oA1 oA'1 en n = stepCanonical κ oA2 oA'2 en n := by
  unfold stepCanonical StepData.canonical
  rw [relabelPair_order_indep κ oA1 oA2 oA'1 oA'2 hA hA' n,
    crossAll_order_indep oA'1 oA'2 hA']

end ImplicitAtlas.Full.EQ.MFLocalPushStep
end
