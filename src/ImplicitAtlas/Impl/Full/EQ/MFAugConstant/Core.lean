import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Impl.Full.EQ.MFAugHorizontal.Main

/-!
# Constant generators, horizontal differential, and zero-column projection (Pardon §8.7)

Core definitions and lemmas for `EQ_MF_AUG_CONSTANT`:
* `IsConst`, `mkConstGen`, `baseMap`: canonical form of generators constant on simplex factors;
* `augmentedHorizDiff_constGen`: the horizontal differential on a constant generator;
* `proj`: projection to the zero column `mfChain`, a left inverse to `augZero` and a chain map
  on the constant subcomplex.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFAugConstant

open Classical
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFHoriz

variable {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X]

/-- A canonical point of the standard `d`-simplex (vertex `0`). -/
def basePt (d : ℕ) : mfSimplex d :=
  ⟨fun i => if i = 0 then 1 else 0,
   fun i => by dsimp only; split_ifs <;> norm_num,
   by simp⟩

/-- A generator is constant on its simplex factors. -/
def IsConst (g : AugmentedGen Y A X) : Prop :=
  ∀ (m : Y.toFaceIndex.cell g.i) (v w : (a : A) → mfSimplex (g.k a)),
    g.f (m, v) = g.f (m, w)

/-- The underlying continuous map on the manifold cell obtained by evaluating at `basePt`. -/
def baseMap (g : AugmentedGen Y A X) : C(Y.toFaceIndex.cell g.i, X) where
  toFun m := g.f (m, fun a => basePt (g.k a))
  continuous_toFun := g.cont.comp (continuous_id.prod_mk continuous_const)

/-- Construct a constant augmented generator from a manifold member, multi-degree, and base map. -/
def mkConstGen (i : I) (k : A →₀ ℕ) (f₀ : C(Y.toFaceIndex.cell i, X)) :
    AugmentedGen Y A X where
  i := i
  k := k
  f := fun z => f₀ z.1
  cont := f₀.continuous.comp continuous_fst

theorem isConst_mkConstGen (i : I) (k : A →₀ ℕ) (f₀ : C(Y.toFaceIndex.cell i, X)) :
    IsConst (Y := Y) (A := A) (mkConstGen i k f₀) :=
  fun _ _ _ => rfl

theorem baseMap_mkConstGen (i : I) (k : A →₀ ℕ) (f₀ : C(Y.toFaceIndex.cell i, X)) :
    baseMap (Y := Y) (A := A) (mkConstGen i k f₀) = f₀ := by
  ext m
  rfl

theorem eq_mkConstGen {g : AugmentedGen Y A X} (hg : IsConst g) :
    g = mkConstGen g.i g.k (baseMap g) := by
  cases g with
  | mk i k f cont =>
    simp only [mkConstGen, baseMap]
    congr 1
    funext ⟨m, v⟩
    exact hg m v (fun a => basePt (k a))

theorem augGen_congr_f (n : ℕ) {i : I} {k : A →₀ ℕ}
    {f₁ f₂ : Y.toFaceIndex.cell i × ((a : A) → mfSimplex (k a)) → X}
    {c₁ : Continuous f₁} {c₂ : Continuous f₂} (hf : f₁ = f₂) (x : MFOr Y.toFaceIndex i) :
    augGen n (⟨i, k, f₁, c₁⟩ : AugmentedGen Y A X) x = augGen n ⟨i, k, f₂, c₂⟩ x := by
  subst hf
  rfl

theorem augGen_eq_mkConstGen (n : ℕ) {g : AugmentedGen Y A X} (hg : IsConst g)
    (x : AugmentedOr Y A X g) :
    augGen n g x = augGen n (mkConstGen g.i g.k (baseMap g)) x := by
  cases g with
  | mk i k f cont =>
    apply augGen_congr_f n
    funext ⟨m, v⟩
    exact hg m v (fun a => basePt (k a))

theorem hface_mkConstGen (i : I) (k : A →₀ ℕ) (f₀ : C(Y.toFaceIndex.cell i, X))
    (a : A) (ha : 0 < k a) (j : Fin (k a + 1)) :
    hface (Y := Y) (mkConstGen i k f₀) a ha j = mkConstGen i (augDec k a) f₀ :=
  rfl

/-- Restrict a base map to a face `s` of `i`. -/
def restrictBaseMap (Y : MFSet I) (i : I) (s : Y.toFaceIndex.face i)
    (f₀ : C(Y.toFaceIndex.cell i, X)) :
    C(Y.toFaceIndex.cell (Y.toFaceIndex.child i s), X) where
  toFun m := f₀ (Y.toFaceIndex.incl i s m)
  continuous_toFun := f₀.continuous.comp (incl_continuous Y i s)

theorem vface_mkConstGen (i : I) (k : A →₀ ℕ) (f₀ : C(Y.toFaceIndex.cell i, X))
    (s : Y.toFaceIndex.face i) :
    vface (Y := Y) (mkConstGen i k f₀) s =
      mkConstGen (Y.toFaceIndex.child i s) k (restrictBaseMap Y i s f₀) :=
  rfl

/-! ### Alternating sum of signs and horizontal differential on constant generators -/

theorem sum_neg_one_pow_fin (m : ℕ) :
    (∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ)) = if m % 2 = 0 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    rcases Nat.even_or_odd m with hm | hm
    · have h1 : m % 2 = 0 := Nat.even_iff.1 hm
      have h2 : (m + 1) % 2 ≠ 0 := by omega
      have h3 : Odd (m + 1) := by rw [Nat.odd_iff]; omega
      rw [if_pos h1, if_neg h2, h3.neg_one_pow]
      ring
    · have h1 : m % 2 ≠ 0 := by rw [Nat.odd_iff] at hm; omega
      have h2 : (m + 1) % 2 = 0 := by rw [Nat.odd_iff] at hm; omega
      have h3 : Even (m + 1) := by rw [Nat.even_iff]; omega
      rw [if_neg h1, if_pos h2, h3.neg_one_pow]
      ring

theorem augmentedHorizDiff_constGen [LinearOrder A] (n : ℕ) (i : I) (k : A →₀ ℕ)
    (f₀ : C(Y.toFaceIndex.cell i, X)) (x : MFOr Y.toFaceIndex i) :
    augmentedHorizDiff Y A X n (augGen (n + 1) (mkConstGen i k f₀) x) =
      ∑ a ∈ k.support,
        if k a % 2 = 0 then
          ((-1 : ℤ) ^ ((Y.toFaceIndex.obj i).topDim + below k a)) •
            augGen n (mkConstGen i (augDec k a) f₀) x
        else 0 := by
  rw [augmentedHorizDiff_augGen]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : 0 < k a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha)
  have hterm : ∀ j : Fin (k a + 1),
      (if ha0 : 0 < k a then
        hsign Y i k a j.val • augGen n (hface (mkConstGen i k f₀) a ha0 j) x else 0) =
      (((-1 : ℤ) ^ ((Y.toFaceIndex.obj i).topDim + below k a)) * (-1 : ℤ) ^ j.val) •
        augGen n (mkConstGen i (augDec k a) f₀) x := by
    intro j
    rw [dif_pos ha']
    change hsign Y i k a j.val • augGen n (mkConstGen i (augDec k a) f₀) x = _
    unfold hsign below
    rw [← pow_add]
  trans (∑ j : Fin (k a + 1),
      (((-1 : ℤ) ^ ((Y.toFaceIndex.obj i).topDim + below k a)) * (-1 : ℤ) ^ j.val) •
        augGen n (mkConstGen i (augDec k a) f₀) x)
  · exact Finset.sum_congr rfl fun j _ => hterm j
  · rw [← Finset.sum_smul, ← Finset.mul_sum, sum_neg_one_pow_fin]
    split_ifs <;> simp

/-! ### Projection to the zero column -/

/-- Project an augmented chain to the zero column (`k = 0`). -/
def proj (Y : MFSet I) (A X : Type) [TopologicalSpace X] (n : ℕ) :
    augmentedChain Y A X n →ₗ[ℤ] mfChain Y.toFaceIndex X n :=
  DirectSum.toModule ℤ (AugmentedGenN Y A X n) (mfChain Y.toFaceIndex X n) fun g =>
    if hk : g.1.k = 0 then
      DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun p => MFOr Y.toFaceIndex p.1.1)
        ⟨⟨g.1.i, baseMap g.1⟩, by
          have hd : (Y.toFaceIndex.obj g.1.i).topDim + g.1.k.sum (fun _ m => m) = n := g.2
          simp [hk] at hd
          exact hd⟩
    else 0

theorem proj_augGen_zero (n : ℕ) (i : I) (f₀ : C(Y.toFaceIndex.cell i, X))
    (hd : (Y.toFaceIndex.obj i).topDim = n) (x : MFOr Y.toFaceIndex i) :
    proj Y A X n (augGen n (mkConstGen i 0 f₀) x) =
      DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun p => MFOr Y.toFaceIndex p.1.1)
        ⟨⟨i, f₀⟩, hd⟩ x := by
  have hdeg : AugmentedGen.degree Y A (mkConstGen i (0 : A →₀ ℕ) f₀) = n := by
    simpa [AugmentedGen.degree, augmentedDegree, mkConstGen] using hd
  rw [augGen_of_degree hdeg]
  unfold proj
  rw [DirectSum.toModule_lof]
  dsimp only [mkConstGen]
  rw [dif_pos rfl]
  rfl

theorem proj_augGen_ne_zero (n : ℕ) (g : AugmentedGen Y A X) (hk : g.k ≠ 0)
    (x : AugmentedOr Y A X g) :
    proj Y A X n (augGen n g x) = 0 := by
  by_cases hdeg : AugmentedGen.degree Y A g = n
  · rw [augGen_of_degree hdeg]
    unfold proj
    rw [DirectSum.toModule_lof, dif_neg hk]
    rfl
  · rw [augGen_of_ne hdeg, map_zero]

theorem proj_augZero (Y : MFSet I) (A X : Type) [TopologicalSpace X] (n : ℕ)
    (w : mfChain Y.toFaceIndex X n) :
    proj Y A X n (augZero Y A X n w) = w := by
  change ((proj Y A X n).comp (augZero Y A X n)) w = (LinearMap.id (R := ℤ)) w
  refine LinearMap.congr_fun ?_ w
  refine DirectSum.linearMap_ext ℤ fun p => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply]
  unfold augZero
  rw [DirectSum.toModule_lof]
  unfold proj
  rw [DirectSum.toModule_lof]
  dsimp only
  rw [dif_pos rfl]
  rfl

theorem augZero_mfDiff_gen (n : ℕ) (p : MFGen Y.toFaceIndex X (n + 1)) (x : MFOr Y.toFaceIndex p.1.1) :
    augZero Y A X n (mfDiff Y.toFaceIndex X n
      (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n + 1)) (fun q => MFOr Y.toFaceIndex q.1.1) p x)) =
      augmentedDiff Y A X n (augGen (n + 1) (mkConstGen p.1.1 0 p.1.2) x) := by
  haveI : Fintype (Y.toFaceIndex.face p.1.1) := Fintype.ofFinite _
  haveI : Fintype (Y.face (mkConstGen p.1.1 (0 : A →₀ ℕ) p.1.2).i) := Fintype.ofFinite _
  rw [augmentedDiff_augGen]
  unfold mfDiff
  rw [DirectSum.toModule_lof]
  unfold mfDiffGen
  rw [finsum_eq_sum_of_fintype]
  erw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr (by ext s; simp) fun s _ => ?_
  by_cases hc : Codim1 Y (mkConstGen p.1.1 (0 : A →₀ ℕ) p.1.2).i s
  · rw [if_pos hc]
    have hcont : Continuous (restrictCell Y.toFaceIndex p.1.1 s ⇑p.1.2) :=
      p.1.2.continuous.comp (incl_continuous Y p.1.1 s)
    have hcond : (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 =
        (Y.toFaceIndex.obj p.1.1).topDim ∧
        Continuous (restrictCell Y.toFaceIndex p.1.1 s ⇑p.1.2) := ⟨hc, hcont⟩
    rw [dif_pos hcond]
    dsimp only [LinearMap.comp_apply]
    unfold augZero
    rw [DirectSum.toModule_lof]
    have hdeg : AugmentedGen.degree Y A (vface (mkConstGen p.1.1 (0 : A →₀ ℕ) p.1.2) s) = n := by
      have h1 : (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 =
          (Y.toFaceIndex.obj p.1.1).topDim := hc
      have h2 : (Y.toFaceIndex.obj p.1.1).topDim = n + 1 := p.2
      simp only [AugmentedGen.degree, augmentedDegree, vface, mkConstGen, Finsupp.sum_zero_index,
        add_zero]
      omega
    rw [augGen_of_degree hdeg]
    rfl
  · rw [if_neg hc, dif_neg (fun h' => hc h'.1), LinearMap.zero_apply, map_zero]

theorem proj_augmentedDiff_constGen (n : ℕ) (i : I) (k : A →₀ ℕ)
    (f₀ : C(Y.toFaceIndex.cell i, X)) (hd : AugmentedGen.degree Y A (mkConstGen i k f₀) = n + 1)
    (x : MFOr Y.toFaceIndex i) :
    proj Y A X n (augmentedDiff Y A X n (augGen (n + 1) (mkConstGen i k f₀) x)) =
      mfDiff Y.toFaceIndex X n (proj Y A X (n + 1) (augGen (n + 1) (mkConstGen i k f₀) x)) := by
  by_cases hk : k = 0
  · subst hk
    have hq : (Y.toFaceIndex.obj i).topDim = n + 1 := by
      simpa [AugmentedGen.degree, augmentedDegree, mkConstGen] using hd
    rw [proj_augGen_zero (n + 1) i f₀ hq x, ← augZero_mfDiff_gen n ⟨⟨i, f₀⟩, hq⟩ x, proj_augZero]
  · rw [proj_augGen_ne_zero (n + 1) (mkConstGen i k f₀) hk x, map_zero]
    haveI : Fintype (Y.face (mkConstGen i k f₀).i) := Fintype.ofFinite _
    rw [augmentedDiff_augGen, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs
    · exact proj_augGen_ne_zero n (vface (mkConstGen i k f₀) s) hk _
    · exact map_zero _

theorem proj_augmentedHorizDiff_constGen [LinearOrder A] (n : ℕ) (i : I) (k : A →₀ ℕ)
    (f₀ : C(Y.toFaceIndex.cell i, X)) (x : MFOr Y.toFaceIndex i) :
    proj Y A X n (augmentedHorizDiff Y A X n (augGen (n + 1) (mkConstGen i k f₀) x)) = 0 := by
  rw [augmentedHorizDiff_constGen, map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  split_ifs with heven
  · rw [map_smul]
    have hpos : 0 < k a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha)
    have hne : augDec k a ≠ 0 := by
      intro h0
      have h1 : augDec k a a = 0 := by rw [h0]; rfl
      rw [augDec_same] at h1
      omega
    rw [proj_augGen_ne_zero n (mkConstGen i (augDec k a) f₀) hne x, smul_zero]
  · exact map_zero _

/-- The constant subcomplex `S n` as defined in the target statement. -/
def constSubmodule (Y : MFSet I) (A X : Type) [TopologicalSpace X] (n : ℕ) :
    Submodule ℤ (augmentedChain Y A X n) :=
  Submodule.span ℤ
    {x : augmentedChain Y A X n | ∃ g : AugmentedGenN Y A X n,
      IsConst g.1 ∧
      x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenN Y A X n)
        (fun p => AugmentedOr Y A X p.1) g)}

theorem proj_totalDiff_mem (h : AugmentedHorizontal Y A X) (n : ℕ)
    {c : augmentedChain Y A X (n + 1)} (hc : c ∈ constSubmodule Y A X (n + 1)) :
    proj Y A X n (augmentedTotalDiff h n c) = mfDiff Y.toFaceIndex X n (proj Y A X (n + 1) c) := by
  letI := h.indexOrder
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨g, hg, x, rfl⟩
    have hdg : AugmentedGen.degree Y A g.1 = n + 1 := g.2
    rw [← augGen_of_degree hdg]
    have heq : g.1 = mkConstGen g.1.i g.1.k (baseMap g.1) := eq_mkConstGen hg
    have hdg' : AugmentedGen.degree Y A (mkConstGen g.1.i g.1.k (baseMap g.1)) = n + 1 :=
      heq ▸ hdg
    rw [augGen_eq_mkConstGen (n + 1) hg x]
    unfold augmentedTotalDiff
    rw [LinearMap.add_apply, h.d_eq n, map_add,
      proj_augmentedDiff_constGen n g.1.i g.1.k (baseMap g.1) hdg' x,
      proj_augmentedHorizDiff_constGen n g.1.i g.1.k (baseMap g.1) x, add_zero]
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro a x _ hx
    simp [map_smul, hx]

end ImplicitAtlas.Full.EQ.MFAugConstant

end
