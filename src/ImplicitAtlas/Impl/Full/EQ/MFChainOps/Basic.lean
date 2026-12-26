import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Transport

/-!
# The augmented chains of §8.7.3 on generators

`augGen n g` is the degree-`n` chain carried by the generator `g` (zero if `g` has another
degree).  The vertical and the horizontal differential are written on these chains, and the
chains supported in a subspace are shown to be stable under both.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical

variable {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X]

/-- The chain carried by one generator, in degree `n` (zero if the degree is not `n`). -/
def augGen (n : ℕ) (g : AugmentedGen Y A X) :
    AugmentedOr Y A X g →ₗ[ℤ] augmentedChain Y A X n :=
  if h : AugmentedGen.degree Y A g = n then
    DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun q => AugmentedOr Y A X q.1) ⟨g, h⟩
  else 0

theorem augGen_of_degree {n : ℕ} {g : AugmentedGen Y A X} (h : AugmentedGen.degree Y A g = n)
    (x : AugmentedOr Y A X g) :
    augGen n g x = DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun q => AugmentedOr Y A X q.1)
      ⟨g, h⟩ x := by
  unfold augGen
  rw [dif_pos h]

theorem augGen_of_ne {n : ℕ} {g : AugmentedGen Y A X} (h : AugmentedGen.degree Y A g ≠ n)
    (x : AugmentedOr Y A X g) : augGen n g x = 0 := by
  unfold augGen
  rw [dif_neg h]
  rfl

/-- Linear maps out of the augmented chains are determined on the generators. -/
theorem augChain_hom_ext {n : ℕ} {P : Type} [AddCommGroup P] [Module ℤ P]
    (F G : augmentedChain Y A X n →ₗ[ℤ] P)
    (h : ∀ (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g),
      AugmentedGen.degree Y A g = n → F (augGen n g x) = G (augGen n g x)) : F = G := by
  refine DirectSum.linearMap_ext ℤ fun q => LinearMap.ext fun x => ?_
  have h1 := h q.1 x q.2
  rw [augGen_of_degree q.2] at h1
  exact h1

/-! ### The vertical differential -/

theorem incl_continuous (Y : MFSet I) (i : I) (s : Y.toFaceIndex.face i) :
    Continuous (Y.toFaceIndex.incl i s) :=
  continuous_induced_rng.2 (IsPLMap.continuous_induced (Y.valid.2 i s).2.2.2.2.2.1)

instance face_finite (Y : MFSet I) (i : I) : Finite (Y.toFaceIndex.face i) :=
  (Y.valid.1 i).2.1

/-- The face `s` is of codimension one. -/
def Codim1 (Y : MFSet I) (i : I) (s : Y.toFaceIndex.face i) : Prop :=
  (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 = (Y.toFaceIndex.obj i).topDim

/-- The restriction of a generator to a face of its member. -/
def vface (g : AugmentedGen Y A X) (s : Y.toFaceIndex.face g.i) : AugmentedGen Y A X where
  i := Y.toFaceIndex.child g.i s
  k := g.k
  f := fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.i s) × ((a : A) → mfSimplex (g.k a)) =>
    g.f (Y.toFaceIndex.incl g.i s z.1, z.2)
  cont := g.cont.comp (((incl_continuous Y g.i s).comp continuous_fst).prod_mk continuous_snd)

theorem degree_vface (g : AugmentedGen Y A X) (s : Y.toFaceIndex.face g.i) (h : Codim1 Y g.i s) :
    AugmentedGen.degree Y A (vface g s) + 1 = AugmentedGen.degree Y A g := by
  unfold AugmentedGen.degree augmentedDegree vface
  unfold Codim1 at h
  dsimp only
  omega

theorem augmentedDiff_augGen (n : ℕ) (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g)
    [Fintype (Y.toFaceIndex.face g.i)] :
    augmentedDiff Y A X n (augGen (n + 1) g x) =
      ∑ s : Y.toFaceIndex.face g.i,
        if Codim1 Y g.i s then augGen n (vface g s) (faceOr Y.toFaceIndex g.i s x) else 0 := by
  by_cases h : AugmentedGen.degree Y A g = n + 1
  · rw [augGen_of_degree h]
    unfold augmentedDiff
    rw [DirectSum.toModule_lof]
    unfold augmentedDiffGen
    rw [finsum_eq_sum_of_fintype]
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hc : Codim1 Y g.i s
    · rw [if_pos hc]
      have hd : AugmentedGen.degree Y A (vface g s) = n := by
        have := degree_vface g s hc
        omega
      rw [augGen_of_degree hd]
      have hcond : (Y.toFaceIndex.obj (Y.toFaceIndex.child g.i s)).topDim + 1
          = (Y.toFaceIndex.obj g.i).topDim ∧
          Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.i s) ×
            ((a : A) → mfSimplex (g.k a)) => g.f (Y.toFaceIndex.incl g.i s z.1, z.2)) :=
        ⟨hc, (vface g s).cont⟩
      rw [dif_pos hcond]
      rfl
    · rw [if_neg hc, dif_neg (fun h' => hc h'.1)]
      rfl
  · rw [augGen_of_ne h, map_zero]
    refine (Finset.sum_eq_zero fun s _ => ?_).symm
    split_ifs with hc
    · refine augGen_of_ne (fun h' => h ?_) _
      have := degree_vface g s hc
      omega
    · rfl

/-! ### The horizontal differential -/

/-- The restriction of a generator to the `j`-th face of its simplex factor at `a`. -/
def hface (g : AugmentedGen Y A X) (a : A) (ha : 0 < g.k a) (j : Fin (g.k a + 1)) :
    AugmentedGen Y A X where
  i := g.i
  k := augDec g.k a
  f := fun z => g.f (z.1, augFace g.k a ha j z.2)
  cont := g.cont.comp (continuous_fst.prod_mk
    ((augFace g.k a ha j).continuous.comp continuous_snd))

theorem degree_hface (g : AugmentedGen Y A X) (a : A) (ha : 0 < g.k a) (j : Fin (g.k a + 1)) :
    AugmentedGen.degree Y A (hface g a ha j) + 1 = AugmentedGen.degree Y A g := by
  unfold AugmentedGen.degree augmentedDegree hface
  have := augDec_sum g.k a ha
  dsimp only
  omega

/-- The sign of the `j`-th face at `a`: `(-1)^(dim M + Σ_{b<a} k_b + j)`. -/
def hsign [LinearOrder A] (Y : MFSet I) (i : I) (k : A →₀ ℕ) (a : A) (j : ℕ) : ℤ :=
  (-1) ^ ((Y.toFaceIndex.obj i).topDim + (k.support.filter fun b => b < a).sum (fun b => k b) + j)

theorem augmentedHorizDiff_augGen [LinearOrder A] (n : ℕ) (g : AugmentedGen Y A X)
    (x : AugmentedOr Y A X g) :
    augmentedHorizDiff Y A X n (augGen (n + 1) g x) =
      ∑ a ∈ g.k.support, ∑ j : Fin (g.k a + 1),
        if ha : 0 < g.k a then hsign Y g.i g.k a j.val • augGen n (hface g a ha j) x else 0 := by
  by_cases h : AugmentedGen.degree Y A g = n + 1
  · rw [augGen_of_degree h]
    unfold augmentedHorizDiff
    rw [DirectSum.toModule_lof]
    unfold augmentedHorizGen
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    erw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha : 0 < g.k a
    · have hd : AugmentedGen.degree Y A (hface g a ha j) = n := by
        have := degree_hface g a ha j
        omega
      rw [dif_pos ha, dif_pos ha, augGen_of_degree hd]
      rfl
    · rw [dif_neg ha, dif_neg ha]
      rfl
  · rw [augGen_of_ne h, map_zero]
    refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_).symm
    split_ifs with ha
    · rw [augGen_of_ne (fun h' => h (by
        have := degree_hface g a ha j
        omega)), smul_zero]
    · rfl

/-! ### Chains supported in a subspace -/

/-- The chains spanned by the generators whose image lies in `T` (relative chains, (8.7.23)). -/
def augmentedSubspaceChains (Y : MFSet I) (A : Type) (T : Set X) (n : ℕ) :
    Submodule ℤ (augmentedChain Y A X n) :=
  Submodule.span ℤ {c | ∃ (g : AugmentedGenN Y A X n) (a : AugmentedOr Y A X g.1),
    Set.range g.1.f ⊆ T ∧
    c = DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun z => AugmentedOr Y A X z.1) g a}

theorem augGen_mem_subspace {T : Set X} {n : ℕ} (g : AugmentedGen Y A X)
    (x : AugmentedOr Y A X g) (h : Set.range g.f ⊆ T) :
    augGen n g x ∈ augmentedSubspaceChains Y A T n := by
  by_cases hd : AugmentedGen.degree Y A g = n
  · rw [augGen_of_degree hd]
    exact Submodule.subset_span ⟨⟨g, hd⟩, x, h, rfl⟩
  · rw [augGen_of_ne hd]
    exact Submodule.zero_mem _

/-- To map the chains supported in `T` into a submodule it suffices to treat the generators. -/
theorem subspaceChains_le_comap {T : Set X} {n : ℕ} {P : Type} [AddCommGroup P] [Module ℤ P]
    (F : augmentedChain Y A X n →ₗ[ℤ] P) (N : Submodule ℤ P)
    (h : ∀ (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g),
      AugmentedGen.degree Y A g = n → Set.range g.f ⊆ T → F (augGen n g x) ∈ N) :
    augmentedSubspaceChains Y A T n ≤ N.comap F := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, a, hg, rfl⟩
  have h1 := h g.1 a g.2 hg
  rwa [augGen_of_degree g.2] at h1

theorem augmentedDiff_mem_subspace {T : Set X} {n : ℕ} (c : augmentedChain Y A X (n + 1))
    (hc : c ∈ augmentedSubspaceChains Y A T (n + 1)) :
    augmentedDiff Y A X n c ∈ augmentedSubspaceChains Y A T n := by
  refine subspaceChains_le_comap (augmentedDiff Y A X n) (augmentedSubspaceChains Y A T n)
    (fun g x _ hg => ?_) hc
  letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
  rw [augmentedDiff_augGen]
  refine Submodule.sum_mem _ fun s _ => ?_
  split_ifs
  · refine augGen_mem_subspace _ _ ?_
    rintro _ ⟨z, rfl⟩
    exact hg ⟨_, rfl⟩
  · exact Submodule.zero_mem _

theorem augmentedHorizDiff_mem_subspace [LinearOrder A] {T : Set X} {n : ℕ}
    (c : augmentedChain Y A X (n + 1)) (hc : c ∈ augmentedSubspaceChains Y A T (n + 1)) :
    augmentedHorizDiff Y A X n c ∈ augmentedSubspaceChains Y A T n := by
  refine subspaceChains_le_comap (augmentedHorizDiff Y A X n) (augmentedSubspaceChains Y A T n)
    (fun g x _ hg => ?_) hc
  rw [augmentedHorizDiff_augGen]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ (augGen_mem_subspace _ _ ?_)
    rintro _ ⟨z, rfl⟩
    exact hg ⟨_, rfl⟩
  · exact Submodule.zero_mem _

end ImplicitAtlas.Full.EQ.MFChainOps

end
