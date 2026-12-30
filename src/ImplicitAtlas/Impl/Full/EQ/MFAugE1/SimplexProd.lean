import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains

/-!
# Simplex product contraction and compact-open exponential law (`EQ_MF_AUG_E1`)

For a multi-degree `k : A →₀ ℕ`, the simplex product `SimplexProd A k = (a : A) → mfSimplex (k a)`
is compact Hausdorff (hence locally compact) and contracts onto its canonical vertex `baseProd A k`.
This induces a deformation retraction of `C(SimplexProd A k, X)` onto `X`.
-/

noncomputable section

open Set Filter Topology

namespace ImplicitAtlas.Full.EQ.MFAugE1

/-- The product of standard simplices indexed by `A` with multi-degree `k`. -/
abbrev SimplexProd (A : Type) (k : A →₀ ℕ) : Type :=
  (a : A) → mfSimplex (k a)

/-- The standard `n`-simplex is compact as a closed subset of the unit cube `[0, 1]^{n+1}`. -/
theorem isCompact_mfSimplex (n : ℕ) : IsCompact (stdSimplex ℝ (Fin (n + 1))) := by
  have hsub : stdSimplex ℝ (Fin (n + 1)) ⊆ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    have hle : x i ≤ ∑ j : Fin (n + 1), x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    linarith [hx.2]
  have hclosed : IsClosed (stdSimplex ℝ (Fin (n + 1))) := by
    have h1 : IsClosed {x : Fin (n + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (n + 1) → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

instance instCompactSpaceMfSimplex (n : ℕ) : CompactSpace (mfSimplex n) :=
  isCompact_iff_compactSpace.mp (isCompact_mfSimplex n)

instance instCompactSpaceSimplexProd (A : Type) (k : A →₀ ℕ) : CompactSpace (SimplexProd A k) :=
  Pi.compactSpace

instance instLocallyCompactSpaceSimplexProd (A : Type) (k : A →₀ ℕ) :
    LocallyCompactSpace (SimplexProd A k) :=
  inferInstance

/-- Vertex `0` of the standard `d`-simplex. -/
def basePt (d : ℕ) : mfSimplex d :=
  ⟨fun i => if i = 0 then 1 else 0,
   fun i => by dsimp only; split_ifs <;> norm_num,
   by simp⟩

/-- The canonical basepoint of `SimplexProd A k`. -/
def baseProd (A : Type) (k : A →₀ ℕ) : SimplexProd A k :=
  fun a => basePt (k a)

/-- Transport `SimplexProd A k₁` along an equality `k₁ = k₂`. -/
def castSimplexProd {A : Type} {k₁ k₂ : A →₀ ℕ} (hk : k₁ = k₂) :
    SimplexProd A k₁ ≃ₜ SimplexProd A k₂ := by
  subst hk
  exact Homeomorph.refl _

/-- Coordinatewise linear contraction of `SimplexProd A k` to `baseProd A k`. -/
def contractionHomotopy (A : Type) (k : A →₀ ℕ) :
    C(SimplexProd A k × unitInterval, SimplexProd A k) where
  toFun p a :=
    ⟨fun i => (1 - (p.2 : ℝ)) * (p.1 a).1 i + (p.2 : ℝ) * (basePt (k a)).1 i,
     ⟨fun i => by
        have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
        have ht1 : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.mpr p.2.2.2
        exact add_nonneg (mul_nonneg ht1 ((p.1 a).2.1 i)) (mul_nonneg ht0 ((basePt (k a)).2.1 i)),
      by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (p.1 a).2.2, (basePt (k a)).2.2]
        ring⟩⟩
  continuous_toFun := by
    refine continuous_pi fun a => Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    have h1 : Continuous (fun p : SimplexProd A k × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous (fun p : SimplexProd A k × unitInterval => (p.1 a).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp ((continuous_apply a).comp continuous_fst))
    exact ((continuous_const.sub h1).mul h2).add (h1.mul continuous_const)

@[simp] theorem contractionHomotopy_zero (A : Type) (k : A →₀ ℕ) (v : SimplexProd A k) :
    contractionHomotopy A k (v, 0) = v := by
  funext a
  apply Subtype.ext
  funext i
  change (1 - (0 : ℝ)) * (v a).1 i + (0 : ℝ) * (basePt (k a)).1 i = (v a).1 i
  ring

@[simp] theorem contractionHomotopy_one (A : Type) (k : A →₀ ℕ) (v : SimplexProd A k) :
    contractionHomotopy A k (v, 1) = baseProd A k := by
  funext a
  apply Subtype.ext
  funext i
  change (1 - (1 : ℝ)) * (v a).1 i + (1 : ℝ) * (basePt (k a)).1 i = (basePt (k a)).1 i
  ring

/-- Evaluation of `C(SimplexProd A k, X)` at the canonical basepoint. -/
def evalBase (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ) :
    C(C(SimplexProd A k, X), X) where
  toFun φ := φ (baseProd A k)
  continuous_toFun := continuous_eval_const (baseProd A k)

/-- Inclusion of `X` into `C(SimplexProd A k, X)` as constant maps. -/
def constMap (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ) :
    C(X, C(SimplexProd A k, X)) where
  toFun x := ContinuousMap.const (SimplexProd A k) x
  continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

theorem evalBase_comp_constMap (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ) :
    (evalBase A X k).comp (constMap A X k) = ContinuousMap.id X := by
  ext x
  rfl

/-- Homotopy from `id` to `constMap.comp evalBase` on `C(SimplexProd A k, X)`. -/
def mapSpaceHomotopy (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ) :
    C(C(SimplexProd A k, X) × unitInterval, C(SimplexProd A k, X)) where
  toFun p :=
    ⟨fun v => p.1 (contractionHomotopy A k (v, p.2)),
     p.1.continuous.comp ((contractionHomotopy A k).continuous.comp
       (continuous_id.prod_mk continuous_const))⟩
  continuous_toFun := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hmap : Continuous (fun q : (C(SimplexProd A k, X) × unitInterval) × SimplexProd A k =>
        (q.1.1, contractionHomotopy A k (q.2, q.1.2))) :=
      (continuous_fst.comp continuous_fst).prod_mk
        ((contractionHomotopy A k).continuous.comp
          (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)))
    exact continuous_eval.comp hmap

theorem mapSpaceHomotopy_zero (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ)
    (φ : C(SimplexProd A k, X)) :
    mapSpaceHomotopy A X k (φ, 0) = (ContinuousMap.id _) φ := by
  ext v
  exact congrArg φ (contractionHomotopy_zero A k v)

theorem mapSpaceHomotopy_one (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ)
    (φ : C(SimplexProd A k, X)) :
    mapSpaceHomotopy A X k (φ, 1) = ((constMap A X k).comp (evalBase A X k)) φ := by
  ext v
  exact congrArg φ (contractionHomotopy_one A k v)

end ImplicitAtlas.Full.EQ.MFAugE1

end
