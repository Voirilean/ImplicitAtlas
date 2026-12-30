import ImplicitAtlas.Impl.Full.EQ.MFAugE1.SimplexProd
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductFace

/-!
# Column chain isomorphism `augmentedChainK Y A X k (|k| + q) ≃ mfChain Y C(∏ Δ^{k_a}, X) q`

Using the compact-open exponential law for the compact Hausdorff product `SimplexProd A k`,
the fixed multi-degree column complex `augmentedChainK Y A X k` (shifted by `colDeg k = Σ_a k a`)
is isomorphic as a chain complex to `mfChain Y.toFaceIndex C(SimplexProd A k, X)`.
-/

noncomputable section
set_option maxHeartbeats 800000

open Set Filter Topology
open Classical

namespace ImplicitAtlas.Full.EQ.MFAugE1

open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

/-- Total simplex degree `|k| = ∑_a k a`. -/
abbrev colDeg {A : Type} (k : A →₀ ℕ) : ℕ := k.sum (fun _ n => n)

variable {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ)

theorem isEmpty_augmentedGenKN_of_lt {n : ℕ} (hn : n < colDeg k) :
    IsEmpty (AugmentedGenKN Y A X k n) := by
  refine ⟨fun g => ?_⟩
  have h1 : (Y.toFaceIndex.obj g.1.1.i).topDim + g.1.1.k.sum (fun _ m => m) = n := g.1.2
  rw [g.2] at h1
  dsimp only [colDeg] at hn
  omega

theorem augmentedChainK_eq_zero_of_lt {n : ℕ} (hn : n < colDeg k)
    (x : augmentedChainK Y A X k n) : x = 0 := by
  refine DirectSum.induction_on x rfl
    (fun g _ => False.elim ((isEmpty_augmentedGenKN_of_lt Y A X k hn).false g)) ?_
  intro u v hu hv
  rw [hu, hv, add_zero]

/-- Bijection between column generators in degree `colDeg k + q` and MF generators into
`C(SimplexProd A k, X)` of degree `q`. -/
def genToMF (q : ℕ) :
    AugmentedGenKN Y A X k (colDeg k + q) ≃ MFGen Y.toFaceIndex C(SimplexProd A k, X) q where
  toFun g :=
    let f' : C(Y.toFaceIndex.cell g.1.1.i × SimplexProd A k, X) :=
      ⟨fun z => g.1.1.f (z.1, (castSimplexProd g.2).symm z.2),
       g.1.1.cont.comp (continuous_fst.prod_mk ((castSimplexProd g.2).symm.continuous.comp continuous_snd))⟩
    ⟨⟨g.1.1.i, f'.curry⟩, by
      dsimp only
      have h1 : (Y.toFaceIndex.obj g.1.1.i).topDim + g.1.1.k.sum (fun _ m => m) =
          k.sum (fun _ m => m) + q := g.1.2
      rw [g.2] at h1
      omega⟩
  invFun p :=
    let f : augmentedSource (Y.toFaceIndex.cell p.1.1) A k → X := fun z => (p.1.2 z.1) z.2
    have hf : Continuous f :=
      continuous_eval.comp ((p.1.2.continuous.comp continuous_fst).prod_mk continuous_snd)
    ⟨⟨⟨p.1.1, k, f, hf⟩, by
      show (Y.toFaceIndex.obj p.1.1).topDim + colDeg k = colDeg k + q
      rw [p.2, Nat.add_comm]⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨⟨i, k', f, cont⟩, hdeg⟩, hk⟩
    change k' = k at hk
    subst hk
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv p := by
    rcases p with ⟨⟨i, f⟩, hdeg⟩
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext m v
    rfl

/-- Forward chain map `augmentedChainK Y A X k (|k| + q) →ₗ[ℤ] mfChain Y C(SimplexProd A k, X) q`. -/
def toColMF (q : ℕ) :
    augmentedChainK Y A X k (colDeg k + q) →ₗ[ℤ] mfChain Y.toFaceIndex C(SimplexProd A k, X) q :=
  DirectSum.toModule ℤ (AugmentedGenKN Y A X k (colDeg k + q)) _ fun g =>
    DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
      (fun p => MFOr Y.toFaceIndex p.1.1) (genToMF Y A X k q g)

/-- Inverse chain map `mfChain Y C(SimplexProd A k, X) q →ₗ[ℤ] augmentedChainK Y A X k (|k| + q)`. -/
def fromColMF (q : ℕ) :
    mfChain Y.toFaceIndex C(SimplexProd A k, X) q →ₗ[ℤ] augmentedChainK Y A X k (colDeg k + q) :=
  DirectSum.toModule ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q) _ fun p =>
    DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q))
      (fun g => AugmentedOr Y A X g.1.1) ((genToMF Y A X k q).symm p)

@[simp] theorem toColMF_lof (q : ℕ) (g : AugmentedGenKN Y A X k (colDeg k + q))
    (ω : AugmentedOr Y A X g.1.1) :
    toColMF Y A X k q
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q))
        (fun p => AugmentedOr Y A X p.1.1) g ω) =
    DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
      (fun p => MFOr Y.toFaceIndex p.1.1) (genToMF Y A X k q g) ω := by
  unfold toColMF
  rw [DirectSum.toModule_lof]
  rfl

@[simp] theorem fromColMF_lof (q : ℕ) (p : MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
    (ω : MFOr Y.toFaceIndex p.1.1) :
    fromColMF Y A X k q
      (DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
        (fun r => MFOr Y.toFaceIndex r.1.1) p ω) =
    DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q))
      (fun g => AugmentedOr Y A X g.1.1) ((genToMF Y A X k q).symm p) ω := by
  unfold fromColMF
  rw [DirectSum.toModule_lof]
  rfl

private theorem lof_aug_congr {n : ℕ} {g₁ g₂ : AugmentedGenKN Y A X k n} (he : g₁ = g₂)
    (u : AugmentedOr Y A X g₁.1.1) (v : AugmentedOr Y A X g₂.1.1) (huv : HEq u v) :
    DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun r => AugmentedOr Y A X r.1.1) g₁ u =
      DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun r => AugmentedOr Y A X r.1.1) g₂ v := by
  subst he
  cases eq_of_heq huv
  rfl

private theorem lof_mf_congr {q : ℕ} {p₁ p₂ : MFGen Y.toFaceIndex C(SimplexProd A k, X) q}
    (he : p₁ = p₂) (u : MFOr Y.toFaceIndex p₁.1.1) (v : MFOr Y.toFaceIndex p₂.1.1) (huv : HEq u v) :
    DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
      (fun r => MFOr Y.toFaceIndex r.1.1) p₁ u =
    DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
      (fun r => MFOr Y.toFaceIndex r.1.1) p₂ v := by
  subst he
  cases eq_of_heq huv
  rfl

theorem fromColMF_toColMF (q : ℕ) (x : augmentedChainK Y A X k (colDeg k + q)) :
    fromColMF Y A X k q (toColMF Y A X k q x) = x := by
  refine DirectSum.induction_on x (by simp) (fun g ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  change fromColMF Y A X k q (toColMF Y A X k q
    (DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q))
      (fun r => AugmentedOr Y A X r.1.1) g ω)) =
    DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q))
      (fun r => AugmentedOr Y A X r.1.1) g ω
  rw [toColMF_lof, fromColMF_lof]
  exact lof_aug_congr Y A X k ((genToMF Y A X k q).symm_apply_apply g) ω ω HEq.rfl

theorem toColMF_fromColMF (q : ℕ) (y : mfChain Y.toFaceIndex C(SimplexProd A k, X) q) :
    toColMF Y A X k q (fromColMF Y A X k q y) = y := by
  refine DirectSum.induction_on y (by simp) (fun p ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  change toColMF Y A X k q (fromColMF Y A X k q
    (DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
      (fun r => MFOr Y.toFaceIndex r.1.1) p ω)) =
    DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) q)
      (fun r => MFOr Y.toFaceIndex r.1.1) p ω
  rw [fromColMF_lof, toColMF_lof]
  exact lof_mf_congr Y A X k ((genToMF Y A X k q).apply_symm_apply p) ω ω HEq.rfl

/-- `toColMF` intertwines `augmentedDiffK` with `mfDiff`. -/
theorem toColMF_diff (q : ℕ) (x : augmentedChainK Y A X k (colDeg k + q + 1)) :
    toColMF Y A X k q (augmentedDiffK Y A X k (colDeg k + q) x) =
      mfDiff Y.toFaceIndex C(SimplexProd A k, X) q (toColMF Y A X k (q + 1) x) := by
  refine DirectSum.induction_on x (by simp) (fun g ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, hu, hv])
  rcases g with ⟨⟨⟨i, k', f, cont⟩, hdeg⟩, hk⟩
  change k' = k at hk
  subst k'
  letI : ∀ j : I, Fintype (Y.toFaceIndex.face j) := fun j => @Fintype.ofFinite _ (Y.valid.1 j).2.1
  change toColMF Y A X k q (augmentedDiffK Y A X k (colDeg k + q)
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q + 1))
        (fun r => AugmentedOr Y A X r.1.1) ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩ ω)) =
    mfDiff Y.toFaceIndex C(SimplexProd A k, X) q (toColMF Y A X k (q + 1)
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + (q + 1)))
        (fun r => AugmentedOr Y A X r.1.1) ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩ ω))
  let fcur : C(Y.toFaceIndex.cell i, C(SimplexProd A k, X)) :=
    (genToMF Y A X k (q + 1) ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩).1.2
  have hdeg_i : (Y.toFaceIndex.obj i).topDim = q + 1 := by
    have h1 : (Y.toFaceIndex.obj i).topDim + colDeg k = colDeg k + (q + 1) := hdeg
    omega
  rw [toColMF_lof]
  change toColMF Y A X k q (augmentedDiffK Y A X k (colDeg k + q)
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q + 1))
        (fun r => AugmentedOr Y A X r.1.1) ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩ ω)) =
    mfDiff Y.toFaceIndex C(SimplexProd A k, X) q
      (DirectSum.lof ℤ (MFGen Y.toFaceIndex C(SimplexProd A k, X) (q + 1))
        (fun p => MFOr Y.toFaceIndex p.1.1) ⟨⟨i, fcur⟩, hdeg_i⟩ ω)
  have hfcur_apply : ∀ m v, fcur m v = f (m, v) := fun _ _ => rfl
  clear_value fcur
  unfold augmentedDiffK mfDiff
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  unfold augmentedDiffGenK mfDiffGen
  dsimp only
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.coeFn_sum, LinearMap.coeFn_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcont1 : Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child i s) × SimplexProd A k =>
      f (Y.toFaceIndex.incl i s z.1, z.2)) :=
    cont.comp (((incl_continuous Y i s).comp continuous_fst).prod_mk continuous_snd)
  have hcont2 : Continuous (restrictCell Y.toFaceIndex i s ⇑fcur) :=
    fcur.continuous.comp (incl_continuous Y i s)
  by_cases hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
      (Y.toFaceIndex.obj i).topDim
  · rw [dif_pos ⟨hdim, hcont1⟩, dif_pos ⟨hdim, hcont2⟩,
      LinearMap.comp_apply, LinearMap.comp_apply, toColMF_lof]
    have hdeg_s : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim = q := by omega
    have hdeg_s_aug : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + colDeg k =
        colDeg k + q := by omega
    let fcur1 : C(Y.toFaceIndex.cell (Y.toFaceIndex.child i s), C(SimplexProd A k, X)) :=
      (genToMF Y A X k q ⟨⟨⟨Y.toFaceIndex.child i s, k,
        fun z => f (Y.toFaceIndex.incl i s z.1, z.2), hcont1⟩, hdeg_s_aug⟩, rfl⟩).1.2
    have hgen_s : genToMF Y A X k q ⟨⟨⟨Y.toFaceIndex.child i s, k,
        fun z => f (Y.toFaceIndex.incl i s z.1, z.2), hcont1⟩, hdeg_s_aug⟩, rfl⟩ =
        ⟨⟨Y.toFaceIndex.child i s, fcur1⟩, hdeg_s⟩ := rfl
    have hfcur_eq : fcur1 = ⟨restrictCell Y.toFaceIndex i s ⇑fcur, hcont2⟩ := by
      ext m v
      exact (hfcur_apply (Y.toFaceIndex.incl i s m) v).symm
    have hp : genToMF Y A X k q ⟨⟨⟨Y.toFaceIndex.child i s, k,
        fun z => f (Y.toFaceIndex.incl i s z.1, z.2), hcont1⟩, hdeg_s_aug⟩, rfl⟩ =
        ⟨⟨Y.toFaceIndex.child i s, ⟨restrictCell Y.toFaceIndex i s ⇑fcur, hcont2⟩⟩, hdeg_s⟩ := by
      rw [hgen_s, hfcur_eq]
    exact lof_mf_congr Y A X k hp _ _ HEq.rfl
  · rw [dif_neg (fun h => hdim h.1), dif_neg (fun h => hdim h.1),
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem fromColMF_diff (q : ℕ) (y : mfChain Y.toFaceIndex C(SimplexProd A k, X) (q + 1)) :
    augmentedDiffK Y A X k (colDeg k + q) (fromColMF Y A X k (q + 1) y) =
      fromColMF Y A X k q (mfDiff Y.toFaceIndex C(SimplexProd A k, X) q y) := by
  have h := toColMF_diff Y A X k q (fromColMF Y A X k (q + 1) y)
  rw [toColMF_fromColMF] at h
  have h' := congrArg (fromColMF Y A X k q) h
  rwa [fromColMF_toColMF] at h'

theorem augmentedCyclesK_colDeg :
    augmentedCyclesK Y A X k (colDeg k) = ⊤ := by
  cases hd : colDeg k with
  | zero => rfl
  | succ d' =>
    rw [eq_top_iff]
    intro x _
    change augmentedDiffK Y A X k d' x = 0
    exact augmentedChainK_eq_zero_of_lt Y A X k (by omega) _

theorem mem_augmentedCyclesK_iff (q : ℕ) (z : augmentedChainK Y A X k (colDeg k + q)) :
    z ∈ augmentedCyclesK Y A X k (colDeg k + q) ↔
      toColMF Y A X k q z ∈ mfCycles Y.toFaceIndex C(SimplexProd A k, X) q := by
  cases q with
  | zero =>
    simp [augmentedCyclesK_colDeg, mfCycles]
  | succ q =>
    change augmentedDiffK Y A X k (colDeg k + q) z = 0 ↔
      mfDiff Y.toFaceIndex C(SimplexProd A k, X) q (toColMF Y A X k (q + 1) z) = 0
    rw [← toColMF_diff]
    exact ⟨fun h => by rw [h, map_zero], fun h => by
      have h' := congrArg (fromColMF Y A X k q) h
      rwa [fromColMF_toColMF, map_zero] at h'⟩

theorem mem_augmentedBoundariesK_iff (q : ℕ) (z : augmentedChainK Y A X k (colDeg k + q)) :
    z ∈ augmentedBoundariesK Y A X k (colDeg k + q) ↔
      toColMF Y A X k q z ∈ mfBoundaries Y.toFaceIndex C(SimplexProd A k, X) q := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨toColMF Y A X k (q + 1) b, (toColMF_diff Y A X k q b).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨fromColMF Y A X k (q + 1) b, ?_⟩
    have h := congrArg (fromColMF Y A X k q) hb
    rw [fromColMF_toColMF] at h
    rw [fromColMF_diff, h]

/-- Forward homology map `H_{|k|+q}(C^k) →ₗ[ℤ] H^Y_q(C(SimplexProd A k, X))`. -/
noncomputable def toColMFH (q : ℕ) :
    augmentedColumnHomology Y A X k (colDeg k + q) →ₗ[ℤ]
      mfHomology Y.toFaceIndex C(SimplexProd A k, X) q :=
  Submodule.mapQ _ _
    { toFun := fun z => ⟨toColMF Y A X k q z.1, (mem_augmentedCyclesK_iff Y A X k q z.1).1 z.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    fun z hz => by
      change toColMF Y A X k q z.1 ∈ mfBoundaries Y.toFaceIndex C(SimplexProd A k, X) q
      exact (mem_augmentedBoundariesK_iff Y A X k q z.1).1 hz

/-- Inverse homology map `H^Y_q(C(SimplexProd A k, X)) →ₗ[ℤ] H_{|k|+q}(C^k)`. -/
noncomputable def fromColMFH (q : ℕ) :
    mfHomology Y.toFaceIndex C(SimplexProd A k, X) q →ₗ[ℤ]
      augmentedColumnHomology Y A X k (colDeg k + q) :=
  Submodule.mapQ _ _
    { toFun := fun z => ⟨fromColMF Y A X k q z.1, (mem_augmentedCyclesK_iff Y A X k q _).2 (by
        rw [toColMF_fromColMF]; exact z.2)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    fun z hz => by
      change fromColMF Y A X k q z.1 ∈ augmentedBoundariesK Y A X k (colDeg k + q)
      rw [mem_augmentedBoundariesK_iff, toColMF_fromColMF]
      exact hz

theorem toColMFH_bijective (q : ℕ) : Function.Bijective ⇑(toColMFH Y A X k q) := by
  have hleft : Function.LeftInverse (fromColMFH Y A X k q) (toColMFH Y A X k q) := by
    intro x
    refine Quotient.inductionOn' x fun z => ?_
    change Submodule.Quotient.mk ⟨fromColMF Y A X k q (toColMF Y A X k q z.1), _⟩ =
      Submodule.Quotient.mk z
    congr 1
    exact Subtype.ext (fromColMF_toColMF Y A X k q z.1)
  have hright : Function.RightInverse (fromColMFH Y A X k q) (toColMFH Y A X k q) := by
    intro y
    refine Quotient.inductionOn' y fun z => ?_
    change Submodule.Quotient.mk ⟨toColMF Y A X k q (fromColMF Y A X k q z.1), _⟩ =
      Submodule.Quotient.mk z
    congr 1
    exact Subtype.ext (toColMF_fromColMF Y A X k q z.1)
  exact ⟨hleft.injective, hright.surjective⟩

end ImplicitAtlas.Full.EQ.MFAugE1

end
