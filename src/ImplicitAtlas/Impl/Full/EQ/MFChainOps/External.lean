import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Cross
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductOr
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductFace

/-!
# The external product of augmented chains with disjoint index sets (Pardon (8.7.1), (8.7.15))

For a valid morphism `μ : Y × Y' → Z` of face-indexed families with `Z` an MF-set, `extCross` is
the bilinear map

`augmentedChain Y A X p × augmentedChain Y' B X' q → augmentedChain Z (A ⊕ₗ B) (X × X') n`

which takes the generators `(M_i × ∏Δ^{k_a} → X)` and `(M'_{i'} × ∏Δ^{k'_b} → X')` to the
generator `M_i × M'_{i'} × ∏Δ^{k_a} × ∏Δ^{k'_b} → X × X'`, with multi-degree the concatenation of
`k` and `k'` (the indices of `A` come before those of `B`), the product orientation, and the sign
`(-1)^(|k| · dim M')`.

`Y × Y'` is only known to be a `FaceIndex` (`ProductIsMFSet` is not proved), and augmented chains
are defined on MF-sets; hence the product is pushed to `Z` along `μ`, as in the product maps
(8.7.15).  If `Y × Y'` is an MF-set one takes `μ = id`.

* The definition has no premise.
* The Leibniz rule for the **horizontal** differential and all naturality statements have no
  premise.
* The Leibniz rule for the **vertical** differential (`augmentedDiff_extCross*`) assumes
  `FaceOrientationWellPosed`, `ProductOrientationWellPosed` and `ProductFaceWellPosed`.
-/

open Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical

/-! ### Concatenation of multi-degrees -/

section Degrees

variable {A B : Type}

/-- The multi-degree on `A ⊕ₗ B` given by `k` on `A` and `k'` on `B`. -/
def extK (k : A →₀ ℕ) (k' : B →₀ ℕ) : (A ⊕ₗ B) →₀ ℕ where
  support := (k.support.disjSum k'.support).map toLex.toEmbedding
  toFun c := Sum.elim k k' (ofLex c)
  mem_support_toFun c := by
    obtain ⟨c, rfl⟩ := toLex.surjective c
    cases c <;> simp [Finsupp.mem_support_iff]

@[simp] theorem extK_inl (k : A →₀ ℕ) (k' : B →₀ ℕ) (a : A) :
    extK k k' (toLex (Sum.inl a)) = k a := rfl

@[simp] theorem extK_inr (k : A →₀ ℕ) (k' : B →₀ ℕ) (b : B) :
    extK k k' (toLex (Sum.inr b)) = k' b := rfl

theorem sum_extK_support {P : Type} [AddCommMonoid P] (k : A →₀ ℕ) (k' : B →₀ ℕ)
    (F : A ⊕ₗ B → P) :
    ∑ c ∈ (extK k k').support, F c =
      ∑ a ∈ k.support, F (toLex (Sum.inl a)) + ∑ b ∈ k'.support, F (toLex (Sum.inr b)) := by
  show ∑ c ∈ (k.support.disjSum k'.support).map toLex.toEmbedding, F c = _
  rw [Finset.sum_map, Finset.sum_disj_sum]
  rfl

theorem total_extK (k : A →₀ ℕ) (k' : B →₀ ℕ) :
    (extK k k').sum (fun _ n => n) = k.sum (fun _ n => n) + k'.sum (fun _ n => n) :=
  sum_extK_support k k' fun c => extK k k' c

theorem augDec_extK_inl (k : A →₀ ℕ) (k' : B →₀ ℕ) (a : A) :
    augDec (extK k k') (toLex (Sum.inl a)) = extK (augDec k a) k' := by
  ext c
  obtain ⟨c, rfl⟩ := toLex.surjective c
  cases c with
  | inl a' =>
    by_cases h : a' = a
    · subst h
      rw [augDec_same, extK_inl, extK_inl, augDec_same]
    · rw [augDec_other _ (toLex.injective.ne (Sum.inl_injective.ne h)), extK_inl, extK_inl,
        augDec_other _ h]
  | inr b => rw [augDec_other _ (toLex.injective.ne Sum.inr_ne_inl), extK_inr, extK_inr]

theorem augDec_extK_inr (k : A →₀ ℕ) (k' : B →₀ ℕ) (b : B) :
    augDec (extK k k') (toLex (Sum.inr b)) = extK k (augDec k' b) := by
  ext c
  obtain ⟨c, rfl⟩ := toLex.surjective c
  cases c with
  | inl a => rw [augDec_other _ (toLex.injective.ne Sum.inl_ne_inr), extK_inl, extK_inl]
  | inr b' =>
    by_cases h : b' = b
    · subst h
      rw [augDec_same, extK_inr, extK_inr, augDec_same]
    · rw [augDec_other _ (toLex.injective.ne (Sum.inr_injective.ne h)), extK_inr, extK_inr,
        augDec_other _ h]

variable [LinearOrder A] [LinearOrder B]

theorem below_extK_inl (k : A →₀ ℕ) (k' : B →₀ ℕ) (a : A) :
    below (extK k k') (toLex (Sum.inl a)) = below k a := by
  unfold below
  rw [Finset.sum_filter, sum_extK_support, Finset.sum_filter]
  have h : ∑ b ∈ k'.support,
      (if toLex (Sum.inr b : A ⊕ B) < toLex (Sum.inl a) then
        extK k k' (toLex (Sum.inr b)) else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => if_neg Sum.Lex.not_inr_lt_inl
  rw [h, add_zero]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Sum.Lex.inl_lt_inl_iff, extK_inl]

theorem below_extK_inr (k : A →₀ ℕ) (k' : B →₀ ℕ) (b : B) :
    below (extK k k') (toLex (Sum.inr b)) = k.sum (fun _ n => n) + below k' b := by
  unfold below
  rw [Finset.sum_filter, sum_extK_support, Finset.sum_filter]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_)
    (Finset.sum_congr rfl fun b' _ => ?_)
  · rw [if_pos (Sum.Lex.inl_lt_inr a b), extK_inl]
  ·
    simp only [Sum.Lex.inr_lt_inr_iff, extK_inr]

end Degrees

/-! ### The product generator -/

section Generators

variable {I I' K : Type} {Y : MFSet I} {Y' : MFSet I'} {Z : MFSet K} {A B X X' : Type}
  [TopologicalSpace X] [TopologicalSpace X']
  (μ : (Y.toFaceIndex.prod Y'.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

/-- The PL isomorphism from the product of two members to the member of `Z`. -/
def extEquiv (i : I) (i' : I') :
    PLEquiv ((Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj i')).emb
      (Z.toFaceIndex.obj (μ.toFun (i, i'))).emb where
  toEquiv := μ.cellMap (i, i')
  pl := (hμ.1 (i, i')).1
  pl_symm := (hμ.1 (i, i')).2.1

include hμ in
private theorem continuous_cellMap_symm_emb (i : I) (i' : I') :
    Continuous (fun y : Z.toFaceIndex.cell (μ.toFun (i, i')) =>
      ((Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj i')).emb ((μ.cellMap (i, i')).symm y)) :=
  IsPLMap.continuous_induced (extEquiv μ hμ i i').pl_symm

include hμ in
theorem continuous_cellMap_symm_fst (i : I) (i' : I') :
    Continuous (fun y : Z.toFaceIndex.cell (μ.toFun (i, i')) =>
      Prod.fst (α := (Y.toFaceIndex.obj i).space) (β := (Y'.toFaceIndex.obj i').space)
        ((μ.cellMap (i, i')).symm y)) := by
  refine continuous_induced_rng.2 ?_
  refine (continuous_pi fun c => (continuous_apply (Fin.castAdd (Y'.toFaceIndex.obj i').amb c)).comp
    (continuous_cellMap_symm_emb μ hμ i i')).congr fun y => funext fun c => ?_
  exact Fin.append_left _ _ c

include hμ in
theorem continuous_cellMap_symm_snd (i : I) (i' : I') :
    Continuous (fun y : Z.toFaceIndex.cell (μ.toFun (i, i')) =>
      Prod.snd (α := (Y.toFaceIndex.obj i).space) (β := (Y'.toFaceIndex.obj i').space)
        ((μ.cellMap (i, i')).symm y)) := by
  refine continuous_induced_rng.2 ?_
  refine (continuous_pi fun c => (continuous_apply (Fin.natAdd (Y.toFaceIndex.obj i).amb c)).comp
    (continuous_cellMap_symm_emb μ hμ i i')).congr fun y => funext fun c => ?_
  exact Fin.append_right _ _ c

theorem le_top_prod (i : I) (i' : I')
    (s : Y.toFaceIndex.face i × Y'.toFaceIndex.face i') :
    s ≤ ((Y.toFaceIndex.obj i).top, (Y'.toFaceIndex.obj i').top) :=
  ⟨(Y.valid.1 i).2.2.2.1 _, (Y'.valid.1 i').2.2.2.1 _⟩

include hμ in
/-- The members of `Z` reached by `μ` have the dimension of the product. -/
theorem topDim_ext (i : I) (i' : I') :
    (Z.toFaceIndex.obj (μ.toFun (i, i'))).topDim =
      (Y.toFaceIndex.obj i).topDim + (Y'.toFaceIndex.obj i').topDim := by
  have h2 : ∀ s, s ≤ (Z.toFaceIndex.obj (μ.toFun (i, i'))).top := (Z.valid.1 _).2.2.2.1
  have h3 : (Z.toFaceIndex.obj (μ.toFun (i, i'))).top =
      μ.stratMap (i, i') ((Y.toFaceIndex.obj i).top, (Y'.toFaceIndex.obj i').top) := by
    refine le_antisymm ?_ (h2 _)
    have := (μ.stratMap (i, i')).monotone (le_top_prod i i'
      ((μ.stratMap (i, i')).symm (Z.toFaceIndex.obj (μ.toFun (i, i'))).top))
    rwa [OrderIso.apply_symm_apply] at this
  unfold PLCellsData.topDim
  rw [h3]
  exact (hμ.1 (i, i')).2.2.2 _

/-- The product of two generators. -/
def extG (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X') :
    AugmentedGen Z (A ⊕ₗ B) (X × X') where
  i := μ.toFun (g.i, g'.i)
  k := extK g.k g'.k
  f := fun z : Z.toFaceIndex.cell (μ.toFun (g.i, g'.i)) ×
      ((c : A ⊕ₗ B) → mfSimplex (extK g.k g'.k c)) =>
    (g.f (((μ.cellMap (g.i, g'.i)).symm z.1).1, fun a => z.2 (toLex (Sum.inl a))),
      g'.f (((μ.cellMap (g.i, g'.i)).symm z.1).2, fun b => z.2 (toLex (Sum.inr b))))
  cont := by
    have hz : Continuous fun z : Z.toFaceIndex.cell (μ.toFun (g.i, g'.i)) ×
        ((c : A ⊕ₗ B) → mfSimplex (extK g.k g'.k c)) => z.1 := continuous_fst
    refine (g.cont.comp (((continuous_cellMap_symm_fst μ hμ g.i g'.i).comp hz).prod_mk ?_)).prod_mk
      (g'.cont.comp (((continuous_cellMap_symm_snd μ hμ g.i g'.i).comp hz).prod_mk ?_))
    · exact continuous_pi fun a => (continuous_apply (toLex (Sum.inl a))).comp continuous_snd
    · exact continuous_pi fun b => (continuous_apply (toLex (Sum.inr b))).comp continuous_snd

theorem degree_extG (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X') :
    AugmentedGen.degree Z (A ⊕ₗ B) (extG μ hμ g g') =
      AugmentedGen.degree Y A g + AugmentedGen.degree Y' B g' := by
  unfold AugmentedGen.degree augmentedDegree extG
  dsimp only
  rw [topDim_ext μ hμ, total_extK]
  omega

/-- The orientation map of the product. -/
def extOr (i : I) (i' : I') :
    OrMod (Y.toFaceIndex.obj i).carrier ⊗[ℤ] OrMod (Y'.toFaceIndex.obj i').carrier →ₗ[ℤ]
      OrMod (Z.toFaceIndex.obj (μ.toFun (i, i'))).carrier :=
  (orLift (transport (extEquiv μ hμ i i')
      (prod_emb_injective (obj_emb_injective Y i) (obj_emb_injective Y' i'))
      (obj_emb_injective Z _)) (transport_neg _ _ _)).comp
    (prodOr (Y.toFaceIndex.obj i) (Y'.toFaceIndex.obj i'))

/-- The sign `(-1)^(|k| · dim M')`. -/
def extSign (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X') : ℤ :=
  (-1) ^ (g.k.sum (fun _ n => n) * (Y'.toFaceIndex.obj g'.i).topDim)

/-- The product of two generators, as a chain of degree `n`. -/
def extGen (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X') :
    AugmentedOr Y A X g ⊗[ℤ] AugmentedOr Y' B X' g' →ₗ[ℤ]
      augmentedChain Z (A ⊕ₗ B) (X × X') n :=
  extSign g g' • (augGen n (extG μ hμ g g')).comp (extOr μ hμ g.i g'.i)

theorem extGen_apply (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X')
    (z : AugmentedOr Y A X g ⊗[ℤ] AugmentedOr Y' B X' g') :
    extGen μ hμ n g g' z = extSign g g' • augGen n (extG μ hμ g g') (extOr μ hμ g.i g'.i z) := rfl

/-- **The external product.** -/
def extCross (p q n : ℕ) :
    augmentedChain Y A X p →ₗ[ℤ] augmentedChain Y' B X' q →ₗ[ℤ]
      augmentedChain Z (A ⊕ₗ B) (X × X') n :=
  DirectSum.toModule ℤ (AugmentedGenN Y A X p) _ fun g =>
    (DirectSum.toModule ℤ (AugmentedGenN Y' B X' q) _ fun g' =>
      (TensorProduct.curry (extGen μ hμ n g.1 g'.1)).flip).flip

theorem extCross_augGen (p q n : ℕ) (g : AugmentedGen Y A X)
    (hg : AugmentedGen.degree Y A g = p) (x : AugmentedOr Y A X g) (g' : AugmentedGen Y' B X')
    (hg' : AugmentedGen.degree Y' B g' = q) (x' : AugmentedOr Y' B X' g') :
    extCross μ hμ p q n (augGen p g x) (augGen q g' x') = extGen μ hμ n g g' (x ⊗ₜ x') := by
  rw [augGen_of_degree hg, augGen_of_degree hg']
  unfold extCross
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

/-- Bilinear maps on augmented chains are determined on pairs of generators. -/
theorem augChain_bilinear_ext {p q : ℕ} {P : Type} [AddCommGroup P] [Module ℤ P]
    (F G : augmentedChain Y A X p →ₗ[ℤ] augmentedChain Y' B X' q →ₗ[ℤ] P)
    (h : ∀ (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g),
      AugmentedGen.degree Y A g = p → ∀ (g' : AugmentedGen Y' B X') (x' : AugmentedOr Y' B X' g'),
        AugmentedGen.degree Y' B g' = q →
          F (augGen p g x) (augGen q g' x') = G (augGen p g x) (augGen q g' x')) : F = G :=
  augChain_hom_ext _ _ fun g x hg => augChain_hom_ext _ _ fun g' x' hg' => h g x hg g' x' hg'

/-! ### The horizontal differential -/

section Horizontal

variable [LinearOrder A] [LinearOrder B]

theorem augGen_hface_extG_inl (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X') (a : A)
    (ha : 0 < g.k a) (j : Fin (g.k a + 1))
    (y : AugmentedOr Z (A ⊕ₗ B) (X × X') (extG μ hμ g g')) :
    augGen n (hface (extG μ hμ g g') (toLex (Sum.inl a)) ha j) y =
      augGen n (extG μ hμ (hface g a ha j) g') y := by
  refine augGen_congr (augDec_extK_inl g.k g'.k a) (fun u w w' hw => ?_) _
  have e1 : (fun a' => augFace (extK g.k g'.k) (toLex (Sum.inl a)) ha j w (toLex (Sum.inl a'))) =
      augFace g.k a ha j (fun a' => w' (toLex (Sum.inl a'))) := by
    funext a'
    apply sval_injective
    by_cases h : a' = a
    · subst h
      have h1 : augDec (extK g.k g'.k) (toLex (Sum.inl a')) (toLex (Sum.inl a')) = g.k a' - 1 := by
        rw [augDec_same, extK_inl]
      have h2 : augDec g.k a' a' = g.k a' - 1 := augDec_same g.k a'
      have y1 : sval (mfSimplexCast h1 (w (toLex (Sum.inl a')))) =
          sval (w (toLex (Sum.inl a'))) := sval_cast _ _
      have y2 : sval (mfSimplexCast h1 (w (toLex (Sum.inl a')))) =
          sval (w' (toLex (Sum.inl a'))) := y1.trans (hw _)
      rw [sval_augFace_same (k := extK g.k g'.k) (a := toLex (Sum.inl a')) ha j w h1 _ y1
          ⟨j.val, by omega⟩ rfl,
        sval_augFace_same (k := g.k) (a := a') ha j (fun c => w' (toLex (Sum.inl c))) h2 _ y2
          ⟨j.val, by omega⟩ rfl]
    · erw [sval_augFace_ne (k := extK g.k g'.k) (a := toLex (Sum.inl a)) ha j w
          (toLex.injective.ne (Sum.inl_injective.ne h)),
        sval_augFace_ne (k := g.k) (a := a) ha j (fun c => w' (toLex (Sum.inl c))) h]
      exact hw _
  have e2 : (fun b => augFace (extK g.k g'.k) (toLex (Sum.inl a)) ha j w (toLex (Sum.inr b))) =
      fun b => w' (toLex (Sum.inr b)) := by
    funext b
    apply sval_injective
    erw [sval_augFace_ne (k := extK g.k g'.k) (a := toLex (Sum.inl a)) ha j w
      (toLex.injective.ne Sum.inr_ne_inl)]
    exact hw _
  show (g.f (((μ.cellMap (g.i, g'.i)).symm u).1,
        fun a' => augFace (extK g.k g'.k) (toLex (Sum.inl a)) ha j w (toLex (Sum.inl a'))),
      g'.f (((μ.cellMap (g.i, g'.i)).symm u).2,
        fun b => augFace (extK g.k g'.k) (toLex (Sum.inl a)) ha j w (toLex (Sum.inr b)))) =
    (g.f (((μ.cellMap (g.i, g'.i)).symm u).1,
        augFace g.k a ha j (fun a' => w' (toLex (Sum.inl a')))),
      g'.f (((μ.cellMap (g.i, g'.i)).symm u).2, fun b => w' (toLex (Sum.inr b))))
  rw [e1, e2]

theorem augGen_hface_extG_inr (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X') (b : B)
    (hb : 0 < g'.k b) (j : Fin (g'.k b + 1))
    (y : AugmentedOr Z (A ⊕ₗ B) (X × X') (extG μ hμ g g')) :
    augGen n (hface (extG μ hμ g g') (toLex (Sum.inr b)) hb j) y =
      augGen n (extG μ hμ g (hface g' b hb j)) y := by
  refine augGen_congr (augDec_extK_inr g.k g'.k b) (fun u w w' hw => ?_) _
  have e1 : (fun b' => augFace (extK g.k g'.k) (toLex (Sum.inr b)) hb j w (toLex (Sum.inr b'))) =
      augFace g'.k b hb j (fun b' => w' (toLex (Sum.inr b'))) := by
    funext b'
    apply sval_injective
    by_cases h : b' = b
    · subst h
      have h1 : augDec (extK g.k g'.k) (toLex (Sum.inr b')) (toLex (Sum.inr b')) = g'.k b' - 1 := by
        rw [augDec_same, extK_inr]
      have h2 : augDec g'.k b' b' = g'.k b' - 1 := augDec_same g'.k b'
      have y1 : sval (mfSimplexCast h1 (w (toLex (Sum.inr b')))) =
          sval (w (toLex (Sum.inr b'))) := sval_cast _ _
      have y2 : sval (mfSimplexCast h1 (w (toLex (Sum.inr b')))) =
          sval (w' (toLex (Sum.inr b'))) := y1.trans (hw _)
      rw [sval_augFace_same (k := extK g.k g'.k) (a := toLex (Sum.inr b')) hb j w h1 _ y1
          ⟨j.val, by omega⟩ rfl,
        sval_augFace_same (k := g'.k) (a := b') hb j (fun c => w' (toLex (Sum.inr c))) h2 _ y2
          ⟨j.val, by omega⟩ rfl]
    · erw [sval_augFace_ne (k := extK g.k g'.k) (a := toLex (Sum.inr b)) hb j w
          (toLex.injective.ne (Sum.inr_injective.ne h)),
        sval_augFace_ne (k := g'.k) (a := b) hb j (fun c => w' (toLex (Sum.inr c))) h]
      exact hw _
  have e2 : (fun a => augFace (extK g.k g'.k) (toLex (Sum.inr b)) hb j w (toLex (Sum.inl a))) =
      fun a => w' (toLex (Sum.inl a)) := by
    funext a
    apply sval_injective
    erw [sval_augFace_ne (k := extK g.k g'.k) (a := toLex (Sum.inr b)) hb j w
      (toLex.injective.ne Sum.inl_ne_inr)]
    exact hw _
  show (g.f (((μ.cellMap (g.i, g'.i)).symm u).1,
        fun a => augFace (extK g.k g'.k) (toLex (Sum.inr b)) hb j w (toLex (Sum.inl a))),
      g'.f (((μ.cellMap (g.i, g'.i)).symm u).2,
        fun b' => augFace (extK g.k g'.k) (toLex (Sum.inr b)) hb j w (toLex (Sum.inr b')))) =
    (g.f (((μ.cellMap (g.i, g'.i)).symm u).1, fun a => w' (toLex (Sum.inl a))),
      g'.f (((μ.cellMap (g.i, g'.i)).symm u).2,
        augFace g'.k b hb j (fun b' => w' (toLex (Sum.inr b')))))
  rw [e1, e2]

/-- The faces of the simplex factors of a product of generators. -/
theorem augmentedHorizDiff_extGen (n : ℕ) (g : AugmentedGen Y A X) (g' : AugmentedGen Y' B X')
    (x : AugmentedOr Y A X g) (x' : AugmentedOr Y' B X' g') :
    augmentedHorizDiff Z (A ⊕ₗ B) (X × X') n (extGen μ hμ (n + 1) g g' (x ⊗ₜ x')) =
      (∑ a ∈ g.k.support, ∑ j : Fin (g.k a + 1),
        if ha : 0 < g.k a then
          hsign Y g.i g.k a j.val • extGen μ hμ n (hface g a ha j) g' (x ⊗ₜ x') else 0) +
      (-1 : ℤ) ^ (AugmentedGen.degree Y A g) •
        ∑ b ∈ g'.k.support, ∑ j : Fin (g'.k b + 1),
          if hb : 0 < g'.k b then
            hsign Y' g'.i g'.k b j.val • extGen μ hμ n g (hface g' b hb j) (x ⊗ₜ x') else 0 := by
  rw [extGen_apply, map_smul, augmentedHorizDiff_augGen]
  change extSign g g' • (∑ c ∈ (extK g.k g'.k).support, _) = _
  rw [sum_extK_support, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_)
    (Finset.sum_congr rfl fun b _ => ?_)
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha : 0 < g.k a
    · have ha' : 0 < (extG μ hμ g g').k (toLex (Sum.inl a)) := ha
      rw [dif_pos ha', dif_pos ha, augGen_hface_extG_inl μ hμ n g g' a ha j, extGen_apply,
        smul_smul, smul_smul]
      congr 1
      have hs := augDec_sum g.k a ha
      show (-1 : ℤ) ^ (g.k.sum (fun _ n => n) * (Y'.toFaceIndex.obj g'.i).topDim) *
          (-1) ^ ((Z.toFaceIndex.obj (μ.toFun (g.i, g'.i))).topDim +
            below (extK g.k g'.k) (toLex (Sum.inl a)) + j.val) =
        (-1) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a + j.val) *
          (-1) ^ ((augDec g.k a).sum (fun _ n => n) * (Y'.toFaceIndex.obj g'.i).topDim)
      rw [topDim_ext μ hμ, below_extK_inl, ← pow_add, ← pow_add]
      refine pow_even_shift (z := (Y'.toFaceIndex.obj g'.i).topDim) ?_
      rw [← hs]
      ring
    · have ha' : ¬ 0 < (extG μ hμ g g').k (toLex (Sum.inl a)) := ha
      rw [dif_neg ha', dif_neg ha, smul_zero]
  · simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hb : 0 < g'.k b
    · have hb' : 0 < (extG μ hμ g g').k (toLex (Sum.inr b)) := hb
      rw [dif_pos hb', dif_pos hb, augGen_hface_extG_inr μ hμ n g g' b hb j, extGen_apply,
        smul_smul, smul_smul, smul_smul]
      congr 1
      show (-1 : ℤ) ^ (g.k.sum (fun _ n => n) * (Y'.toFaceIndex.obj g'.i).topDim) *
          (-1) ^ ((Z.toFaceIndex.obj (μ.toFun (g.i, g'.i))).topDim +
            below (extK g.k g'.k) (toLex (Sum.inr b)) + j.val) =
        (-1) ^ ((Y.toFaceIndex.obj g.i).topDim + g.k.sum (fun _ n => n)) *
            (-1) ^ ((Y'.toFaceIndex.obj g'.i).topDim + below g'.k b + j.val) *
          (-1) ^ (g.k.sum (fun _ n => n) * (Y'.toFaceIndex.obj g'.i).topDim)
      rw [topDim_ext μ hμ, below_extK_inr]
      simp only [← pow_add]
      congr 1
      ring
    · have hb' : ¬ 0 < (extG μ hμ g g').k (toLex (Sum.inr b)) := hb
      rw [dif_neg hb', dif_neg hb, smul_zero, smul_zero]

private theorem horiz_left (p q M : ℕ) (g : AugmentedGen Y A X)
    (hg : AugmentedGen.degree Y A g = p + 1) (x : AugmentedOr Y A X g) (g' : AugmentedGen Y' B X')
    (hg' : AugmentedGen.degree Y' B g' = q) (x' : AugmentedOr Y' B X' g') :
    extCross μ hμ p q M (augmentedHorizDiff Y A X p (augGen (p + 1) g x)) (augGen q g' x') =
      ∑ a ∈ g.k.support, ∑ j : Fin (g.k a + 1),
        if ha : 0 < g.k a then
          hsign Y g.i g.k a j.val • extGen μ hμ M (hface g a ha j) g' (x ⊗ₜ x') else 0 := by
  rw [augmentedHorizDiff_augGen, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with ha
  · rw [map_smul, LinearMap.smul_apply, extCross_augGen]
    · have := degree_hface g a ha j
      omega
    · exact hg'
  · rw [map_zero, LinearMap.zero_apply]

private theorem horiz_right (p q M : ℕ) (g : AugmentedGen Y A X)
    (hg : AugmentedGen.degree Y A g = p) (x : AugmentedOr Y A X g) (g' : AugmentedGen Y' B X')
    (hg' : AugmentedGen.degree Y' B g' = q + 1) (x' : AugmentedOr Y' B X' g') :
    extCross μ hμ p q M (augGen p g x) (augmentedHorizDiff Y' B X' q (augGen (q + 1) g' x')) =
      ∑ b ∈ g'.k.support, ∑ j : Fin (g'.k b + 1),
        if hb : 0 < g'.k b then
          hsign Y' g'.i g'.k b j.val • extGen μ hμ M g (hface g' b hb j) (x ⊗ₜ x') else 0 := by
  rw [augmentedHorizDiff_augGen, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hb
  · rw [map_smul, extCross_augGen]
    · exact hg
    · have := degree_hface g' b hb j
      omega
  · rw [map_zero]

/-- A generator of degree zero has no simplex faces. -/
theorem sum_hface_degree_zero {I₀ : Type} {Y₀ : MFSet I₀} {A₀ X₀ P : Type} [LinearOrder A₀]
    [TopologicalSpace X₀] [AddCommMonoid P] (g : AugmentedGen Y₀ A₀ X₀)
    (hg : AugmentedGen.degree Y₀ A₀ g = 0)
    (F : (a : A₀) → Fin (g.k a + 1) → P) :
    ∑ a ∈ g.k.support, ∑ j : Fin (g.k a + 1), F a j = 0 := by
  refine Finset.sum_eq_zero fun a ha => ?_
  have h1 : g.k a ≤ g.k.sum (fun _ n => n) :=
    Finset.single_le_sum (f := fun c => g.k c) (fun _ _ => Nat.zero_le _) ha
  have h2 := Finsupp.mem_support_iff.1 ha
  unfold AugmentedGen.degree augmentedDegree at hg
  omega

/-- **Leibniz rule for the horizontal differential.** -/
theorem augmentedHorizDiff_extCross (p q M : ℕ) (c : augmentedChain Y A X (p + 1))
    (c' : augmentedChain Y' B X' (q + 1)) :
    augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ (p + 1) (q + 1) (M + 1) c c') =
      extCross μ hμ p (q + 1) M (augmentedHorizDiff Y A X p c) c' +
        (-1 : ℤ) ^ (p + 1) •
          extCross μ hμ (p + 1) q M c (augmentedHorizDiff Y' B X' q c') := by
  have key : (extCross μ hμ (p + 1) (q + 1) (M + 1)).compr₂
        (augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M) =
      (extCross μ hμ p (q + 1) M).comp (augmentedHorizDiff Y A X p) +
        (-1 : ℤ) ^ (p + 1) •
          (extCross μ hμ (p + 1) q M).compl₂ (augmentedHorizDiff Y' B X' q) := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.compl₂_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedHorizDiff_extGen,
      horiz_left μ hμ p (q + 1) M g hg x g' hg' x',
      horiz_right μ hμ (p + 1) q M g hg x g' hg' x', hg]
  exact LinearMap.congr_fun₂ key c c'

theorem augmentedHorizDiff_extCross_zero_left (q M : ℕ) (c : augmentedChain Y A X 0)
    (c' : augmentedChain Y' B X' (q + 1)) :
    augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ 0 (q + 1) (M + 1) c c') =
      extCross μ hμ 0 q M c (augmentedHorizDiff Y' B X' q c') := by
  have key : (extCross μ hμ 0 (q + 1) (M + 1)).compr₂
        (augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M) =
      (extCross μ hμ 0 q M).compl₂ (augmentedHorizDiff Y' B X' q) := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedHorizDiff_extGen,
      horiz_right μ hμ 0 q M g hg x g' hg' x', sum_hface_degree_zero g hg, hg, zero_add,
      pow_zero, one_smul]
  exact LinearMap.congr_fun₂ key c c'

theorem augmentedHorizDiff_extCross_zero_right (p M : ℕ) (c : augmentedChain Y A X (p + 1))
    (c' : augmentedChain Y' B X' 0) :
    augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ (p + 1) 0 (M + 1) c c') =
      extCross μ hμ p 0 M (augmentedHorizDiff Y A X p c) c' := by
  have key : (extCross μ hμ (p + 1) 0 (M + 1)).compr₂
        (augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M) =
      (extCross μ hμ p 0 M).comp (augmentedHorizDiff Y A X p) := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedHorizDiff_extGen,
      horiz_left μ hμ p 0 M g hg x g' hg' x', sum_hface_degree_zero g' hg', smul_zero, add_zero]
  exact LinearMap.congr_fun₂ key c c'

theorem augmentedHorizDiff_extCross_zero_zero (M : ℕ) (c : augmentedChain Y A X 0)
    (c' : augmentedChain Y' B X' 0) :
    augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M (extCross μ hμ 0 0 (M + 1) c c') = 0 := by
  have key : (extCross μ hμ 0 0 (M + 1)).compr₂
        (augmentedHorizDiff Z (A ⊕ₗ B) (X × X') M) = 0 := by
    refine augChain_bilinear_ext _ _ fun g x hg g' x' hg' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.zero_apply]
    rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', augmentedHorizDiff_extGen,
      sum_hface_degree_zero g hg, sum_hface_degree_zero g' hg', smul_zero, add_zero]
  exact LinearMap.congr_fun₂ key c c'

end Horizontal

/-! ### Chains supported in subspaces -/

theorem extCross_mem_subspace {T : Set X} {T' : Set X'} (p q n : ℕ) (c : augmentedChain Y A X p)
    (hc : c ∈ augmentedSubspaceChains Y A T p) (c' : augmentedChain Y' B X' q)
    (hc' : c' ∈ augmentedSubspaceChains Y' B T' q) :
    extCross μ hμ p q n c c' ∈ augmentedSubspaceChains Z (A ⊕ₗ B) (T ×ˢ T') n := by
  refine subspaceChains_le_comap ((extCross μ hμ p q n).flip c')
    (augmentedSubspaceChains Z (A ⊕ₗ B) (T ×ˢ T') n) (fun g x hg hT => ?_) hc
  refine subspaceChains_le_comap (extCross μ hμ p q n (augGen p g x))
    (augmentedSubspaceChains Z (A ⊕ₗ B) (T ×ˢ T') n) (fun g' x' hg' hT' => ?_) hc'
  rw [extCross_augGen μ hμ _ _ _ g hg x g' hg' x', extGen_apply]
  refine Submodule.smul_mem _ _ (augGen_mem_subspace _ _ ?_)
  rintro _ ⟨z, rfl⟩
  exact ⟨hT ⟨_, rfl⟩, hT' ⟨_, rfl⟩⟩

end Generators

end ImplicitAtlas.Full.EQ.MFChainOps

end
