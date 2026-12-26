import ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.Basic
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push

/-!
# Substituting a simplex of `Δ^{k_a} × E` into the simplex factor at `a`

Given a generator `g` of the augmented chains and `ρ : Δ^N → Δ^{k_a} × E`, `plugGen a g ρ` is the
generator with `N` in place of `k_a`, whose factor at `a` runs through `ρ`.  Its faces are
computed here: a face of the factor at `a` is a face of `ρ`, a face of another factor `b` is a face
of `g`, and `ρ = (δ_j × id) ∘ ρ'` corresponds to the face of `g` at `a`.

This is the basic step of the index-wise Eilenberg–Zilber product (Pardon §8.7.3).
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical
open ImplicitAtlas.Full.HA.SmallChains (Pt)

/-! ### The two models of the simplex -/

/-- From the simplex of the augmented chains to the simplex of singular chains. -/
def toPt (n : ℕ) : C(mfSimplex n, Pt n) where
  toFun x := ⟨fun i => (⟨x.1 i, x.2.1 i⟩ : NNReal), by
    show ∑ i : Fin (n + 1), (⟨x.1 i, x.2.1 i⟩ : NNReal) = 1
    refine NNReal.eq ?_
    rw [NNReal.coe_sum]
    exact x.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _

/-- From the simplex of singular chains to the simplex of the augmented chains. -/
def ofPt (n : ℕ) : C(Pt n, mfSimplex n) where
  toFun u := ⟨fun i => (u.val i : ℝ), fun i => NNReal.coe_nonneg _, by
    have h : ∑ i : Fin (n + 1), u.val i = 1 := u.property
    rw [← NNReal.coe_sum, h, NNReal.coe_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

theorem toPt_ofPt {n : ℕ} (u : Pt n) : toPt n (ofPt n u) = u := by
  apply Subtype.ext
  funext i
  exact NNReal.eq rfl

theorem ofPt_toPt {n : ℕ} (x : mfSimplex n) : ofPt n (toPt n x) = x := by
  apply Subtype.ext
  rfl

theorem ofPt_coface {q : ℕ} (j : Fin (q + 2)) (u : Pt q) :
    ofPt (q + 1) (HA.SmallChains.coface q j u) = Simplex.face j (ofPt q u) := by
  apply Subtype.ext
  funext i
  show (((HA.SmallChains.coface q j u).val i : NNReal) : ℝ) =
    ∑ k ∈ Finset.univ.filter (fun k => j.succAbove k = i), ((u.val k : NNReal) : ℝ)
  rw [HA.SmallChains.coface_val, NNReal.coe_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> rfl

/-! ### Barycentric coordinates indexed by natural numbers -/

/-- The `i`-th barycentric coordinate, `i : ℕ`. -/
def sval {n : ℕ} (x : mfSimplex n) (i : ℕ) : ℝ := if h : i < n + 1 then x.1 ⟨i, h⟩ else 0

theorem sval_injective {n : ℕ} : Function.Injective (sval (n := n)) := by
  intro x y h
  apply Subtype.ext
  funext i
  have h1 := congrFun h i.val
  simpa only [sval, dif_pos i.isLt, Fin.eta] using h1

theorem sval_cast {m n : ℕ} (h : m = n) (x : mfSimplex m) : sval (mfSimplexCast h x) = sval x := by
  subst h
  rfl

theorem sval_face_congr {p q : ℕ} (h : p = q) (j : Fin (p + 2)) (j' : Fin (q + 2))
    (hj : j.val = j'.val) (x : mfSimplex p) (y : mfSimplex q) (hxy : sval x = sval y) :
    sval (Simplex.face j x) = sval (Simplex.face j' y) := by
  subst h
  obtain rfl : j = j' := Fin.ext hj
  rw [sval_injective hxy]

section AugFace

variable {A : Type} {k : A →₀ ℕ} {a : A}

theorem sval_augFace_ne (ha : 0 < k a) (j : Fin (k a + 1))
    (w : (b : A) → mfSimplex (augDec k a b)) {b : A} (h : b ≠ a) :
    sval (augFace k a ha j w b) = sval (w b) := by
  show sval (augFaceCoordinate k a ha j b (w b)) = _
  unfold augFaceCoordinate
  rw [dif_neg h]
  exact sval_cast _ _

theorem sval_augFace_same (ha : 0 < k a) (j : Fin (k a + 1))
    (w : (b : A) → mfSimplex (augDec k a b)) {q : ℕ} (h1 : augDec k a a = q) (y : mfSimplex q)
    (hy : sval y = sval (w a)) (j' : Fin (q + 2)) (hj : j'.val = j.val) :
    sval (augFace k a ha j w a) = sval (Simplex.face j' y) := by
  have hd : augDec k a a + 1 = k a := by rw [augDec_same]; omega
  have e : augFaceCoordinate k a ha j a (w a) =
      mfSimplexCast hd (Simplex.face (Fin.cast (by omega) j) (w a)) := by
    unfold augFaceCoordinate
    rw [dif_pos rfl]
    rfl
  show sval (augFaceCoordinate k a ha j a (w a)) = _
  rw [e, sval_cast]
  exact sval_face_congr h1 _ _ hj.symm _ _ hy.symm

end AugFace

/-! ### Replacing the multiplicity at `a` -/

section PlugK

variable {A : Type}

/-- `k` with the multiplicity at `a` replaced by `N`. -/
def plugK (k : A →₀ ℕ) (a : A) (N : ℕ) : A →₀ ℕ := k.erase a + Finsupp.single a N

theorem augDec_eq_plugK (k : A →₀ ℕ) (a : A) : augDec k a = plugK k a (k a - 1) := rfl

theorem plugK_same (k : A →₀ ℕ) (a : A) (N : ℕ) : plugK k a N a = N := by
  unfold plugK
  rw [Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same, zero_add]

theorem plugK_ne (k : A →₀ ℕ) (a : A) (N : ℕ) {b : A} (h : b ≠ a) : plugK k a N b = k b := by
  unfold plugK
  rw [Finsupp.add_apply, Finsupp.erase_ne h, Finsupp.single_eq_of_ne h.symm, add_zero]

theorem plugK_self (k : A →₀ ℕ) (a : A) : plugK k a (k a) = k := Finsupp.erase_add_single a k

theorem support_plugK (k : A →₀ ℕ) (a : A) {N : ℕ} (hN : N ≠ 0) :
    (plugK k a N).support = insert a (k.support.erase a) := by
  ext b
  by_cases h : b = a
  · subst h
    simp [Finsupp.mem_support_iff, plugK_same, hN]
  · simp [Finsupp.mem_support_iff, plugK_ne _ _ _ h, h]

theorem support_plugK_zero (k : A →₀ ℕ) (a : A) : (plugK k a 0).support = k.support.erase a := by
  ext b
  by_cases h : b = a
  · subst h
    simp [Finsupp.mem_support_iff, plugK_same]
  · simp [Finsupp.mem_support_iff, plugK_ne _ _ _ h, h]

theorem sum_plugK_mul (k : A →₀ ℕ) (a : A) (N : ℕ) (w : A → ℕ) :
    (plugK k a N).sum (fun c n => w c * n) + w a * k a =
      k.sum (fun c n => w c * n) + w a * N := by
  unfold plugK
  rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _)]
  have h : w a * k a + (Finsupp.erase a k).sum (fun c n => w c * n) =
      k.sum (fun c n => w c * n) :=
    Finsupp.add_sum_erase' k a (fun c n => w c * n) (fun _ => mul_zero _)
  simp only [Finsupp.sum] at h ⊢
  omega

theorem sum_plugK (k : A →₀ ℕ) (a : A) (N : ℕ) :
    (plugK k a N).sum (fun _ n => n) + k a = k.sum (fun _ n => n) + N := by
  have h := sum_plugK_mul k a N (fun _ => 1)
  simpa only [one_mul] using h

end PlugK

/-! ### The new source -/

section PlugOld

variable {A : Type}

/-- The map of the simplex factors: the factor at `a` runs through `ρ`, the others are unchanged. -/
def plugOld (k : A →₀ ℕ) (a : A) {p N : ℕ} (hp : k a = p) (ρ : C(Pt N, Pt p)) :
    C((b : A) → mfSimplex (plugK k a N b), (b : A) → mfSimplex (k b)) where
  toFun w b :=
    if h : b = a then
      mfSimplexCast (show p = k b by rw [h, hp])
        (ofPt p (ρ (toPt N (mfSimplexCast (plugK_same k a N) (w a)))))
    else mfSimplexCast (plugK_ne k a N h) (w b)
  continuous_toFun := by
    refine continuous_pi fun b => ?_
    by_cases h : b = a
    · simp only [dif_pos h]
      exact (mfSimplexCast _).continuous.comp ((ofPt p).continuous.comp (ρ.continuous.comp
        ((toPt N).continuous.comp ((mfSimplexCast _).continuous.comp (continuous_apply a)))))
    · simp only [dif_neg h]
      exact (mfSimplexCast _).continuous.comp (continuous_apply b)

variable (k : A →₀ ℕ) (a : A) {p N : ℕ} (hp : k a = p) (ρ : C(Pt N, Pt p))
  (w : (b : A) → mfSimplex (plugK k a N b))

theorem plugOld_apply (b : A) : plugOld k a hp ρ w b =
    if h : b = a then
      mfSimplexCast (show p = k b by rw [h, hp])
        (ofPt p (ρ (toPt N (mfSimplexCast (plugK_same k a N) (w a)))))
    else mfSimplexCast (plugK_ne k a N h) (w b) := rfl

theorem sval_plugOld_same : sval (plugOld k a hp ρ w a) =
    sval (ofPt p (ρ (toPt N (mfSimplexCast (plugK_same k a N) (w a))))) := by
  rw [plugOld_apply, dif_pos rfl, sval_cast]

theorem sval_plugOld_ne {b : A} (h : b ≠ a) : sval (plugOld k a hp ρ w b) = sval (w b) := by
  rw [plugOld_apply, dif_neg h, sval_cast]

end PlugOld

/-! ### The new generator and its faces -/

section PlugGen

variable {I : Type} {Y : MFSet I} {A X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- The generator obtained from `g` by letting the factor at `a` run through `ρ`. -/
def plugGen (a : A) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p) (ρ : C(Pt N, Pt p × E)) :
    AugmentedGen Y A (X × E) where
  i := g.i
  k := plugK g.k a N
  f := fun z : Y.toFaceIndex.cell g.i × ((b : A) → mfSimplex (plugK g.k a N b)) =>
    (g.f (z.1, plugOld g.k a hp (ContinuousMap.fst.comp ρ) z.2),
      (ρ (toPt N (mfSimplexCast (plugK_same g.k a N) (z.2 a)))).2)
  cont := by
    refine (g.cont.comp (continuous_fst.prod_mk
      ((plugOld _ _ _ _).continuous.comp continuous_snd))).prod_mk ?_
    exact continuous_snd.comp (ρ.continuous.comp ((toPt N).continuous.comp
      ((mfSimplexCast _).continuous.comp ((continuous_apply a).comp continuous_snd))))

theorem degree_plugGen (a : A) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p)
    (ρ : C(Pt N, Pt p × E)) :
    AugmentedGen.degree Y A (plugGen a g hp ρ) + p = AugmentedGen.degree Y A g + N := by
  unfold AugmentedGen.degree augmentedDegree plugGen
  have := sum_plugK g.k a N
  dsimp only
  omega

/-- Generators with equal members, equal multiplicities and matching maps carry the same chain. -/
theorem augGen_congr {Z : Type} [TopologicalSpace Z] {n : ℕ} {i : I} {k k' : A →₀ ℕ} (hk : k = k')
    {f : augmentedSource (Y.toFaceIndex.cell i) A k → Z}
    {f' : augmentedSource (Y.toFaceIndex.cell i) A k' → Z} {c : Continuous f} {c' : Continuous f'}
    (hf : ∀ (u : Y.toFaceIndex.cell i) (w : (b : A) → mfSimplex (k b))
      (w' : (b : A) → mfSimplex (k' b)), (∀ b, sval (w b) = sval (w' b)) → f (u, w) = f' (u, w'))
    (x : OrMod (Y.toFaceIndex.obj i).carrier) :
    augGen n (⟨i, k, f, c⟩ : AugmentedGen Y A Z) x =
      augGen n (⟨i, k', f', c'⟩ : AugmentedGen Y A Z) x := by
  subst hk
  have : f = f' := funext fun z => hf z.1 z.2 z.2 fun _ => rfl
  subst this
  rfl

/-- A face of the factor at `a` of `plugGen` is `plugGen` of the face of `ρ`. -/
theorem augGen_hface_plug_same (n : ℕ) (a : A) (g : AugmentedGen Y A X) {p L : ℕ}
    (hp : g.k a = p) (ρ : C(Pt (L + 1), Pt p × E)) (ha : 0 < (plugGen a g hp ρ).k a)
    (j : Fin ((plugGen a g hp ρ).k a + 1)) (j' : Fin (L + 2)) (hj : j'.val = j.val)
    (x : AugmentedOr Y A X g) :
    augGen n (hface (plugGen a g hp ρ) a ha j) x =
      augGen n (plugGen a g hp (ρ.comp (HA.SmallChains.coface L j'))) x := by
  have hk' : plugK g.k a (L + 1) a = L + 1 := plugK_same _ _ _
  have hk : augDec (plugK g.k a (L + 1)) a = plugK g.k a L := by
    ext b
    by_cases h : b = a
    · subst h
      rw [augDec_same, plugK_same, plugK_same]
      omega
    · rw [augDec_other _ h, plugK_ne _ _ _ h, plugK_ne _ _ _ h]
  refine augGen_congr hk (fun u w w' hw => ?_) _
  have h1 : augDec (plugK g.k a (L + 1)) a a = L := by
    rw [augDec_same, hk']
    omega
  have key : toPt (L + 1) (mfSimplexCast (plugK_same g.k a (L + 1))
        (augFace (plugK g.k a (L + 1)) a ha j w a)) =
      HA.SmallChains.coface L j' (toPt L (mfSimplexCast (plugK_same g.k a L) (w' a))) := by
    have h2 : mfSimplexCast (plugK_same g.k a (L + 1))
          (augFace (plugK g.k a (L + 1)) a ha j w a) =
        Simplex.face j' (mfSimplexCast (plugK_same g.k a L) (w' a)) := by
      apply sval_injective
      rw [sval_cast]
      exact sval_augFace_same ha j w h1 _ (by rw [sval_cast, hw a]) j' hj
    rw [h2]
    conv_lhs => rw [← ofPt_toPt (mfSimplexCast (plugK_same g.k a L) (w' a))]
    rw [← ofPt_coface, toPt_ofPt]
  show (g.f (u, plugOld g.k a hp (ContinuousMap.fst.comp ρ)
        (augFace (plugK g.k a (L + 1)) a ha j w)),
      (ρ (toPt (L + 1) (mfSimplexCast _ (augFace (plugK g.k a (L + 1)) a ha j w a)))).2) =
    (g.f (u, plugOld g.k a hp (ContinuousMap.fst.comp (ρ.comp (HA.SmallChains.coface L j'))) w'),
      (ρ (HA.SmallChains.coface L j' (toPt L (mfSimplexCast _ (w' a))))).2)
  rw [key]
  have h3 : plugOld g.k a hp (ContinuousMap.fst.comp ρ)
        (augFace (plugK g.k a (L + 1)) a ha j w) =
      plugOld g.k a hp (ContinuousMap.fst.comp (ρ.comp (HA.SmallChains.coface L j'))) w' := by
    funext b
    apply sval_injective
    by_cases h : b = a
    · subst h
      rw [sval_plugOld_same, sval_plugOld_same, key]
      rfl
    · erw [sval_plugOld_ne _ _ _ _ _ h, sval_plugOld_ne _ _ _ _ _ h, sval_augFace_ne ha j w h]
      exact hw b
  rw [h3]

theorem hface_k {g : AugmentedGen Y A X} {a b : A} {p : ℕ} (hp : g.k a = p) (hba : b ≠ a)
    (hb : 0 < g.k b) (j : Fin (g.k b + 1)) : (hface g b hb j).k a = p := by
  show augDec g.k b a = p
  rw [augDec_other g.k hba.symm]
  exact hp

/-- A face of another factor `b` of `plugGen` is `plugGen` of the face of `g`. -/
theorem augGen_hface_plug_ne (n : ℕ) (a : A) (g : AugmentedGen Y A X) {p N : ℕ}
    (hp : g.k a = p) (ρ : C(Pt N, Pt p × E)) {b : A} (hba : b ≠ a)
    (hb' : 0 < (plugGen a g hp ρ).k b) (j : Fin ((plugGen a g hp ρ).k b + 1)) (hb : 0 < g.k b)
    (j' : Fin (g.k b + 1)) (hj : j'.val = j.val) (x : AugmentedOr Y A X g) :
    augGen n (hface (plugGen a g hp ρ) b hb' j) x =
      augGen n (plugGen a (hface g b hb j') (hface_k hp hba hb j') ρ) x := by
  have hk' : plugK g.k a N b = g.k b := plugK_ne _ _ _ hba
  have hk : augDec (plugK g.k a N) b = plugK (augDec g.k b) a N := by
    ext c
    by_cases h : c = a
    · subst h
      rw [augDec_other _ hba.symm, plugK_same, plugK_same]
    · by_cases h' : c = b
      · subst h'
        rw [augDec_same, plugK_ne _ _ _ h, plugK_ne _ _ _ h, augDec_same]
      · rw [augDec_other _ h', plugK_ne _ _ _ h, plugK_ne _ _ _ h, augDec_other _ h']
  refine augGen_congr hk (fun u w w' hw => ?_) _
  have h2 : mfSimplexCast (plugK_same g.k a N) (augFace (plugK g.k a N) b hb' j w a) =
      mfSimplexCast (plugK_same (augDec g.k b) a N) (w' a) := by
    apply sval_injective
    erw [sval_cast, sval_cast, sval_augFace_ne hb' j w hba.symm, hw a]
  have h3 : plugOld g.k a hp (ContinuousMap.fst.comp ρ) (augFace (plugK g.k a N) b hb' j w) =
      augFace g.k b hb j' (plugOld (augDec g.k b) a (hface_k hp hba hb j')
        (ContinuousMap.fst.comp ρ) w') := by
    funext c
    apply sval_injective
    by_cases h : c = a
    · subst h
      rw [sval_plugOld_same, sval_augFace_ne hb j' _ hba.symm, sval_plugOld_same, h2]
    · rw [sval_plugOld_ne _ _ _ _ _ h]
      by_cases h' : c = b
      · subst h'
        have h1 : augDec (plugK g.k a N) c c = g.k c - 1 := by rw [augDec_same, hk']
        have h4 : augDec g.k c c = g.k c - 1 := augDec_same g.k c
        have hq : g.k c - 1 + 1 = g.k c := by omega
        have y1 : sval (mfSimplexCast h1 (w c)) = sval (w c) := sval_cast _ _
        erw [sval_augFace_same hb' j w h1 (mfSimplexCast h1 (w c)) y1 ⟨j.val, by omega⟩ rfl]
        have y2 : sval (mfSimplexCast h1 (w c)) =
            sval (plugOld (augDec g.k c) a (hface_k hp hba hb j') (ContinuousMap.fst.comp ρ) w' c) := by
          rw [y1, sval_plugOld_ne _ _ _ _ _ h, hw c]
        rw [sval_augFace_same hb j' _ h4 (mfSimplexCast h1 (w c)) y2 ⟨j.val, by omega⟩ hj.symm]
      · erw [sval_augFace_ne hb' j w h', sval_augFace_ne hb j' _ h', sval_plugOld_ne _ _ _ _ _ h]
        exact hw c
  show (g.f (u, plugOld g.k a hp (ContinuousMap.fst.comp ρ) (augFace (plugK g.k a N) b hb' j w)),
      (ρ (toPt N (mfSimplexCast _ (augFace (plugK g.k a N) b hb' j w a)))).2) =
    (g.f (u, augFace g.k b hb j' (plugOld (augDec g.k b) a (hface_k hp hba hb j')
        (ContinuousMap.fst.comp ρ) w')),
      (ρ (toPt N (mfSimplexCast _ (w' a)))).2)
  rw [h2, h3]

/-- Composing `ρ` with a face of `Δ^{k_a}` amounts to taking the face of `g` at `a`. -/
theorem augGen_plug_coface (n : ℕ) (a : A) (g : AugmentedGen Y A X) {p N : ℕ}
    (hp : g.k a = p + 1) (ρ : C(Pt N, Pt p × E)) (j : Fin (p + 2)) (ha : 0 < g.k a)
    (j' : Fin (g.k a + 1)) (hj : j'.val = j.val) (hp' : (hface g a ha j').k a = p)
    (x : AugmentedOr Y A X g) :
    augGen n (plugGen a g hp
        (((HA.SmallChains.coface p j).prodMap (ContinuousMap.id E)).comp ρ)) x =
      augGen n (plugGen a (hface g a ha j') hp' ρ) x := by
  have hk : plugK g.k a N = plugK (augDec g.k a) a N := by
    ext c
    by_cases h : c = a
    · subst h
      rw [plugK_same, plugK_same]
    · rw [plugK_ne _ _ _ h, plugK_ne _ _ _ h, augDec_other _ h]
  refine augGen_congr hk (fun u w w' hw => ?_) _
  have h2 : mfSimplexCast (plugK_same g.k a N) (w a) =
      mfSimplexCast (plugK_same (augDec g.k a) a N) (w' a) := by
    apply sval_injective
    rw [sval_cast, sval_cast, hw a]
  have h3 : plugOld g.k a hp (ContinuousMap.fst.comp
        (((HA.SmallChains.coface p j).prodMap (ContinuousMap.id E)).comp ρ)) w =
      augFace g.k a ha j' (plugOld (augDec g.k a) a hp' (ContinuousMap.fst.comp ρ) w') := by
    funext c
    apply sval_injective
    by_cases h : c = a
    · subst h
      rw [sval_plugOld_same, h2]
      have h1 : augDec g.k c c = p := by
        rw [augDec_same]
        omega
      set v := toPt N (mfSimplexCast (plugK_same (augDec g.k c) c N) (w' c)) with hv
      have y : sval (ofPt p (ρ v).1) =
          sval (plugOld (augDec g.k c) c hp' (ContinuousMap.fst.comp ρ) w' c) := by
        rw [sval_plugOld_same, ← hv]
        rfl
      rw [sval_augFace_same ha j' _ h1 _ y j hj.symm, ← ofPt_coface]
      rfl
    · rw [sval_plugOld_ne _ _ _ _ _ h, sval_augFace_ne ha j' _ h, sval_plugOld_ne _ _ _ _ _ h]
      exact hw c
  show (g.f (u, plugOld g.k a hp (ContinuousMap.fst.comp
        (((HA.SmallChains.coface p j).prodMap (ContinuousMap.id E)).comp ρ)) w),
      (ρ (toPt N (mfSimplexCast _ (w a)))).2) =
    (g.f (u, augFace g.k a ha j' (plugOld (augDec g.k a) a hp' (ContinuousMap.fst.comp ρ) w')),
      (ρ (toPt N (mfSimplexCast _ (w' a)))).2)
  rw [h2, h3]

end PlugGen

/-! ### Linear extension in `ρ` -/

section Chains

variable {Z : Type} [TopologicalSpace Z] {M : Type} [AddCommGroup M] [Module ℤ M]

/-- The linear map out of singular chains with the given values on simplices. -/
def chainLift {N : ℕ} (f : C(Pt N, Z) → M) : HA.singularChain ℤ Z N →ₗ[ℤ] M :=
  (Finsupp.linearCombination ℤ f : (C(Pt N, Z) →₀ ℤ) →ₗ[ℤ] M)

theorem chainLift_single {N : ℕ} (f : C(Pt N, Z) → M) (σ : C(Pt N, Z)) :
    chainLift f (HA.SmallChains.single ℤ σ 1) = f σ :=
  (Finsupp.linearCombination_single ℤ (1 : ℤ) σ).trans (one_smul ℤ (f σ))

theorem chain_hom_ext {N : ℕ} (F G : HA.singularChain ℤ Z N →ₗ[ℤ] M)
    (h : ∀ σ : C(Pt N, Z),
      F (HA.SmallChains.single ℤ σ 1) = G (HA.SmallChains.single ℤ σ 1)) : F = G := by
  refine LinearMap.ext fun z => ?_
  refine HA.SmallChains.chain_induction ℤ N (P := fun z => F z = G z) ?_ ?_ ?_ z
  · show F 0 = G 0
    rw [F.map_zero, G.map_zero]
  · intro x y hx hy
    show F (x + y) = G (x + y)
    rw [F.map_add, G.map_add]
    exact congrArg₂ (· + ·) hx hy
  · intro σ c
    show F (HA.SmallChains.single ℤ σ c) = G (HA.SmallChains.single ℤ σ c)
    rw [HA.SmallChains.single_eq_smul, F.map_smul, G.map_smul, h]

end Chains

section Plug

variable {I : Type} {Y : MFSet I} {A X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- The chain of degree `n` obtained by substituting the chain `ρ` into the factor at `a`. -/
def plug (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p) :
    HA.singularChain ℤ (Pt p × E) N →ₗ[ℤ]
      (AugmentedOr Y A X g →ₗ[ℤ] augmentedChain Y A (X × E) n) :=
  chainLift fun ρ => augGen n (plugGen a g hp ρ)

theorem plug_single (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p)
    (ρ : C(Pt N, Pt p × E)) (x : AugmentedOr Y A X g) :
    plug a n g hp (HA.SmallChains.single ℤ ρ 1) x = augGen n (plugGen a g hp ρ) x := by
  unfold plug
  rw [chainLift_single]
  rfl

theorem plug_cast (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N N' : ℕ} (hp : g.k a = p)
    (h : N = N') (ρ : HA.singularChain ℤ (Pt p × E) N) :
    plug a n g hp (cast (congrArg (HA.singularChain ℤ (Pt p × E)) h) ρ) = plug a n g hp ρ := by
  subst h
  rfl

end Plug

end ImplicitAtlas.Full.EQ.MFChainOps

end
