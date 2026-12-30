/-
Card EQ_MF_AUG_HORIZONTAL.
-/
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Basic

/-!
# Faces of the simplex factors of augmented generators

The face maps of the simplex factors of (8.7.24) are written as maps of vertices, the restriction
of a generator to a face is made total in the position of the face, and the simplicial identities
needed for `∂² = 0` (Pardon §8.7.3) are proved.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFHoriz

open Classical
open ImplicitAtlas.Full.EQ.MFChainOps

variable {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X]

/-! ### Maps of simplices induced by maps of vertices -/

theorem map_map {m n p : ℕ} (φ : Fin (n + 1) → Fin (p + 1)) (ψ : Fin (m + 1) → Fin (n + 1))
    (x : mfSimplex m) :
    (Simplex.map φ (Simplex.map ψ x) : mfSimplex p) = Simplex.map (fun i => φ (ψ i)) x := by
  apply Subtype.ext
  funext b
  show ∑ k ∈ Finset.univ.filter (fun k => φ k = b),
      ∑ k' ∈ Finset.univ.filter (fun k' => ψ k' = k), x.1 k' =
    ∑ k' ∈ Finset.univ.filter (fun k' => φ (ψ k') = b), x.1 k'
  rw [← Finset.sum_fiberwise_of_maps_to (g := ψ)
    (s := Finset.univ.filter (fun k' => φ (ψ k') = b))
    (t := Finset.univ.filter (fun k => φ k = b)) (fun i hi => by simpa using hi)]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
  have hk' : φ k = b := by simpa using hk
  ext k'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨by rw [h]; exact hk', h⟩
  · exact fun h => h.2

theorem map_id {m : ℕ} (x : mfSimplex m) : (Simplex.map (fun i => i) x : mfSimplex m) = x := by
  apply Subtype.ext
  funext b
  show ∑ k ∈ Finset.univ.filter (fun k => k = b), x.1 k = x.1 b
  rw [Finset.filter_eq' Finset.univ b, if_pos (Finset.mem_univ b), Finset.sum_singleton]

theorem cast_eq_map {m n : ℕ} (h : m = n) (x : mfSimplex m) :
    mfSimplexCast h x = Simplex.map (Fin.cast (congrArg (· + 1) h)) x := by
  subst h
  exact (map_id x).symm

/-! ### The face maps of the product of simplices -/

theorem augDec_apply (k : A →₀ ℕ) (a c : A) :
    augDec k a c = if c = a then k c - 1 else k c := by
  by_cases h : c = a
  · rw [if_pos h, h, augDec_same]
  · rw [if_neg h, augDec_other k h]

/-- The map of vertices of the `j`-th face of the factor at `a`, in the factor at `b`. -/
def vtx (k : A →₀ ℕ) (a : A) (j : ℕ) (b : A) (i : Fin (augDec k a b + 1)) : Fin (k b + 1) :=
  ⟨min (if b = a ∧ j ≤ i.val then i.val + 1 else i.val) (k b),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The `j`-th face of the factor at `a` of the product of simplices (total in `j`). -/
def fc (k : A →₀ ℕ) (a : A) (j : ℕ) :
    C(((b : A) → mfSimplex (augDec k a b)), ((b : A) → mfSimplex (k b))) where
  toFun x b := Simplex.map (vtx k a j b) (x b)
  continuous_toFun := continuous_pi fun b =>
    (Simplex.map (vtx k a j b)).continuous.comp (continuous_apply b)

theorem augFace_eq_fc (k : A →₀ ℕ) (a : A) (ha : 0 < k a) (j : Fin (k a + 1)) :
    augFace k a ha j = fc k a j.val := by
  refine ContinuousMap.ext fun y => funext fun b => ?_
  show augFaceCoordinate k a ha j b (y b) = Simplex.map (vtx k a j.val b) (y b)
  by_cases h : b = a
  · subst h
    unfold augFaceCoordinate
    rw [dif_pos rfl]
    have hd : augDec k b b + 1 = k b := by rw [augDec_same]; omega
    show mfSimplexCast hd
        (Simplex.map (Fin.succAbove (Fin.cast (by omega) j : Fin (augDec k b b + 2))) (y b)) = _
    rw [cast_eq_map, map_map]
    refine congrArg (fun φ => Simplex.map φ (y b)) (funext fun i => Fin.ext ?_)
    have hi : i.val < augDec k b b + 1 := i.isLt
    show (Fin.succAbove (Fin.cast (by omega) j : Fin (augDec k b b + 2)) i).val =
      min (if b = b ∧ j.val ≤ i.val then i.val + 1 else i.val) (k b)
    unfold Fin.succAbove
    split_ifs with h1 h2 h2
    · rw [Fin.lt_def] at h1
      simp only [Fin.coe_castSucc, Fin.coe_cast] at h1 ⊢
      omega
    · simp only [Fin.coe_castSucc]
      omega
    · simp only [Fin.val_succ]
      omega
    · rw [Fin.lt_def] at h1
      simp only [Fin.coe_castSucc, Fin.coe_cast] at h1
      simp only [true_and, not_le] at h2
      omega
  · unfold augFaceCoordinate
    rw [dif_neg h, cast_eq_map]
    refine congrArg (fun φ => Simplex.map φ (y b)) (funext fun i => Fin.ext ?_)
    have hi : i.val < k b + 1 := lt_of_lt_of_eq i.isLt (by rw [augDec_other k h])
    show i.val = min (if b = a ∧ j.val ≤ i.val then i.val + 1 else i.val) (k b)
    rw [if_neg (fun h' => h h'.1)]
    omega

/-! ### Faces of generators, total in the position -/

/-- The restriction of a generator to the `j`-th face of its simplex factor at `a`. -/
def hf (g : AugmentedGen Y A X) (a : A) (j : ℕ) : AugmentedGen Y A X where
  i := g.i
  k := augDec g.k a
  f := fun z => g.f (z.1, fc g.k a j z.2)
  cont := g.cont.comp (continuous_fst.prod_mk ((fc g.k a j).continuous.comp continuous_snd))

theorem augGen_hface (n : ℕ) (g : AugmentedGen Y A X) (a : A) (ha : 0 < g.k a)
    (j : Fin (g.k a + 1)) (x : AugmentedOr Y A X g) :
    augGen n (hface g a ha j) x = augGen n (hf g a j.val) x := by
  have key : ∀ (f f' : augmentedSource (Y.toFaceIndex.cell g.i) A (augDec g.k a) → X)
      (c : Continuous f) (c' : Continuous f'), f = f' →
      augGen n (⟨g.i, augDec g.k a, f, c⟩ : AugmentedGen Y A X) x =
        augGen n (⟨g.i, augDec g.k a, f', c'⟩ : AugmentedGen Y A X) x := by
    rintro f f' c c' rfl
    rfl
  refine key _ _ _ _ (funext fun z => ?_)
  rw [augFace_eq_fc]

/-- Chains of generators agree when the multi-degrees are equal and the maps correspond. -/
theorem augGen_congr (n : ℕ) (i : I) {k k' : A →₀ ℕ} (hk : k = k')
    (f : augmentedSource (Y.toFaceIndex.cell i) A k → X)
    (f' : augmentedSource (Y.toFaceIndex.cell i) A k' → X) (c : Continuous f) (c' : Continuous f')
    (x : OrMod (Y.toFaceIndex.obj i).carrier)
    (h : ∀ (u : Y.toFaceIndex.cell i) (v : (b : A) → mfSimplex (k b)),
      f (u, v) = f' (u, fun b => mfSimplexCast (congrFun (congrArg DFunLike.coe hk) b) (v b))) :
    augGen n (⟨i, k, f, c⟩ : AugmentedGen Y A X) x =
      augGen n (⟨i, k', f', c'⟩ : AugmentedGen Y A X) x := by
  subst hk
  have : f = f' := funext fun z => h z.1 z.2
  subst this
  rfl

theorem augDec_comm (k : A →₀ ℕ) (a b : A) :
    augDec (augDec k a) b = augDec (augDec k b) a := by
  ext c
  simp only [augDec_apply]
  split_ifs <;> omega

/-- Two faces of the product of simplices agree when their maps of vertices do. -/
theorem augGen_hf_hf (n : ℕ) (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g)
    (a b a' b' : A) (j l j' l' : ℕ)
    (hk : augDec (augDec g.k a) b = augDec (augDec g.k a') b')
    (h : ∀ (c : A) (i : Fin (augDec (augDec g.k a) b c + 1)),
      (vtx g.k a j c (vtx (augDec g.k a) b l c i)).val =
        (vtx g.k a' j' c (vtx (augDec g.k a') b' l' c (Fin.cast (congrArg (· + 1)
          (congrFun (congrArg DFunLike.coe hk) c)) i))).val) :
    augGen n (hf (hf g a j) b l) x = augGen n (hf (hf g a' j') b' l') x := by
  refine augGen_congr n g.i hk _ _ _ _ x fun u v => ?_
  refine congrArg (fun w => g.f (u, w)) (funext fun c => ?_)
  show Simplex.map (vtx g.k a j c) (Simplex.map (vtx (augDec g.k a) b l c) (v c)) =
    Simplex.map (vtx g.k a' j' c) (Simplex.map (vtx (augDec g.k a') b' l' c)
      (mfSimplexCast (congrFun (congrArg DFunLike.coe hk) c) (v c)))
  rw [cast_eq_map, map_map, map_map, map_map]
  exact congrArg (fun φ => Simplex.map φ (v c)) (funext fun i => Fin.ext (h c i))

end ImplicitAtlas.Full.EQ.MFHoriz

end
