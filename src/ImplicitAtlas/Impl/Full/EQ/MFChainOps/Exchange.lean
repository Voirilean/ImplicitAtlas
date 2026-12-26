import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Natural

/-!
# The unit of the index-wise product and the exchange of two indices

The product with the point is the identity, and the products at two different indices `a ≠ b`
with a chain of `E` of degree `m` and a chain of `F` of degree `r` commute up to the Koszul sign
`(-1)^(m·r)`, after the factors `E` and `F` are exchanged.  Both statements are unconditional.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical
open ImplicitAtlas.Full.HA.SmallChains (Pt)

/-! ### The shuffles with a point -/

/-- The only lattice path in `Δ^p × Δ^0`. -/
def latticeZero (p : ℕ) : HA.LatticePath p 0 where
  pos k := (⟨k.val, k.isLt⟩, 0)
  start := rfl
  stop := rfl
  step _ := Or.inl ⟨rfl, rfl⟩

theorem latticePath_zero_eq (p : ℕ) (π : HA.LatticePath p 0) : π = latticeZero p := by
  have h : ∀ k : Fin (p + 0 + 1), (π.pos k).1.val = k.val := by
    intro k
    induction k using Fin.induction with
    | zero => rw [π.start]
    | succ k ih =>
        rcases π.step k with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [h1, ih]
          rfl
        · exfalso
          have h3 := (π.pos k.succ).2.isLt
          omega
  have hpos : π.pos = (latticeZero p).pos := by
    funext k
    refine Prod.ext (Fin.ext (h k)) (Fin.ext ?_)
    have h3 := (π.pos k).2.isLt
    show (π.pos k).2.val = 0
    omega
  cases π
  subst hpos
  rfl

instance (p : ℕ) : Unique (HA.LatticePath p 0) :=
  ⟨⟨latticeZero p⟩, latticePath_zero_eq p⟩

theorem invCount_latticeZero (p : ℕ) : (latticeZero p).invCount = 0 := by
  unfold HA.LatticePath.invCount
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [if_neg]
  show ¬ ((0 : Fin 1).val = (0 : Fin 1).val + 1)
  omega

theorem pathSimplex_latticeZero (p : ℕ) (u : Pt p) :
    (HA.pathSimplex (latticeZero p) u).1 = u := by
  apply Subtype.ext
  funext i
  show HA.pathBary (latticeZero p) (fun k => ((latticeZero p).pos k).1) i u = u.val i
  unfold HA.pathBary
  refine (Finset.sum_eq_single (i : Fin (p + 0 + 1)) (fun k _ hk => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · rw [if_neg (fun h => hk (Fin.ext (by simpa [latticeZero] using congrArg Fin.val h))),
      mul_zero]
  · rw [if_pos (by rfl), mul_one]

section Shuffle

variable {E : Type} [TopologicalSpace E]

theorem ezChain_single (p m : ℕ) (σ : C(Pt m, E)) :
    ezChain p m (HA.SmallChains.single ℤ σ 1) =
      ∑ π : HA.LatticePath p m, (-1 : ℤ) ^ π.invCount •
        HA.SmallChains.single ℤ (HA.shuffleSimplex π (ContinuousMap.id (Pt p)) σ) 1 := by
  unfold ezChain iotaChain
  refine (HA.shuffleChain_apply_single ℤ p m (ContinuousMap.id (Pt p)) σ 1 1).trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  show Finsupp.single _ ((1 : ℤ) * 1 * (-1) ^ π.invCount) =
    (-1 : ℤ) ^ π.invCount • Finsupp.single _ (1 : ℤ)
  rw [one_mul, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The point, as a singular chain of degree zero. -/
def pointChain : HA.singularChain ℤ PUnit 0 :=
  HA.SmallChains.single ℤ (ContinuousMap.const (Pt 0) PUnit.unit) 1

end Shuffle

section Unit

variable {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X] [LinearOrder A]

private theorem augGen_plug_point (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p : ℕ}
    (hp : g.k a = p) (ρ : C(Pt p, Pt p × PUnit)) (hρ : ∀ u, (ρ u).1 = u)
    (x : AugmentedOr Y A X g) :
    augmentedPush Y Y A (X × PUnit) X (FaceIndex.Hom.id Y.toFaceIndex) Prod.fst n
        (augGen n (plugGen a g hp ρ) x) =
      augGen n g x := by
  have e := augmentedPush_augGen (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
    (ContinuousMap.fst : C(X × PUnit, X)) n (plugGen a g hp ρ) x
  refine e.trans ?_
  rw [show pushOr (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) (plugGen a g hp ρ).i x = x from
    LinearMap.congr_fun (pushOr_id g.i) x]
  refine augGen_congr (show plugK g.k a p = g.k by rw [← hp]; exact plugK_self _ _)
    (fun u w w' hw => ?_) _
  have h : plugOld g.k a hp (ContinuousMap.fst.comp ρ) w = w' := by
    funext b
    apply sval_injective
    by_cases h : b = a
    · subst h
      rw [sval_plugOld_same]
      have h1 : (ContinuousMap.fst.comp ρ) (toPt p (mfSimplexCast (plugK_same g.k b p) (w b))) =
          toPt p (mfSimplexCast (plugK_same g.k b p) (w b)) := hρ _
      rw [h1, ofPt_toPt, sval_cast]
      exact hw b
    · rw [sval_plugOld_ne _ _ _ _ _ h]
      exact hw b
  show g.f (u, plugOld g.k a hp (ContinuousMap.fst.comp ρ) w) = g.f (u, w')
  rw [h]

/-- **The product with the point is the identity.** -/
theorem augmentedPush_cross_point (a : A) (n : ℕ) (c : augmentedChain Y A X n) :
    augmentedPush Y Y A (X × PUnit) X (FaceIndex.Hom.id Y.toFaceIndex) Prod.fst n
        (augmentedCross a n n pointChain c) = c := by
  have key : (augmentedPush Y Y A (X × PUnit) X (FaceIndex.Hom.id Y.toFaceIndex) Prod.fst n).comp
      (augmentedCross a n n pointChain) = LinearMap.id := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    rw [LinearMap.comp_apply, augmentedCross_augGen a _ _ _ g hg, LinearMap.id_apply]
    unfold crossGen pointChain
    have h1 : crossSign g.k a 0 = 1 := by
      unfold crossSign
      rw [zero_mul, pow_zero]
    rw [LinearMap.smul_apply, LinearMap.comp_apply, h1, one_smul,
      ezChain_single (g.k a) 0, Fintype.sum_unique]
    have h2 : (default : HA.LatticePath (g.k a) 0) = latticeZero (g.k a) := rfl
    rw [h2, invCount_latticeZero, pow_zero, one_smul]
    erw [plug_single]
    exact augGen_plug_point a n g rfl _ (fun u => pathSimplex_latticeZero _ u) x
  exact LinearMap.congr_fun key c

end Unit

/-! ### Exchange of two indices -/

section Exchange

variable {I : Type} {Y : MFSet I} {A X E F : Type} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace F] [LinearOrder A]

/-- The exchange of the factors `E` and `F`. -/
def exchangeFactors : C((X × E) × F, (X × F) × E) where
  toFun z := ((z.1.1, z.2), z.1.2)
  continuous_toFun := (continuous_fst.fst.prod_mk continuous_snd).prod_mk continuous_fst.snd

theorem plugK_comm (k : A →₀ ℕ) {a b : A} (hab : a ≠ b) (N M : ℕ) :
    plugK (plugK k a N) b M = plugK (plugK k b M) a N := by
  ext c
  by_cases h : c = a
  · subst h
    rw [plugK_ne _ _ _ hab, plugK_same, plugK_same]
  · by_cases h' : c = b
    · subst h'
      rw [plugK_same, plugK_ne _ _ _ h, plugK_same]
    · rw [plugK_ne _ _ _ h', plugK_ne _ _ _ h, plugK_ne _ _ _ h, plugK_ne _ _ _ h']

/-- Substituting at two different indices in either order gives the same generator. -/
theorem augGen_plug_comm (M : ℕ) {a b : A} (hab : a ≠ b) (g : AugmentedGen Y A X) {p q N L : ℕ}
    (hp : g.k a = p) (hq : g.k b = q) (ρ : C(Pt N, Pt p × E)) (ρ' : C(Pt L, Pt q × F))
    (hq' : (plugGen a g hp ρ).k b = q) (hp' : (plugGen b g hq ρ').k a = p)
    (x : AugmentedOr Y A X g) :
    augmentedPush Y Y A ((X × E) × F) ((X × F) × E) (FaceIndex.Hom.id Y.toFaceIndex)
        (exchangeFactors (X := X) (E := E) (F := F)) M
        (augGen M (plugGen b (plugGen a g hp ρ) hq' ρ') x) =
      augGen M (plugGen a (plugGen b g hq ρ') hp' ρ) x := by
  have e := augmentedPush_augGen (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
    (exchangeFactors (X := X) (E := E) (F := F)) M (plugGen b (plugGen a g hp ρ) hq' ρ') x
  refine e.trans ?_
  rw [show pushOr (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
      (plugGen b (plugGen a g hp ρ) hq' ρ').i x = x from LinearMap.congr_fun (pushOr_id g.i) x]
  refine augGen_congr (plugK_comm g.k hab N L) (fun u w w' hw => ?_) _
  have ha : mfSimplexCast (plugK_same g.k a N)
        (plugOld (plugK g.k a N) b hq' (ContinuousMap.fst.comp ρ') w a) =
      mfSimplexCast (plugK_same (plugK g.k b L) a N) (w' a) := by
    apply sval_injective
    rw [sval_cast, sval_cast, sval_plugOld_ne _ _ _ _ _ hab]
    exact hw a
  have hb' : mfSimplexCast (plugK_same g.k b L)
        (plugOld (plugK g.k b L) a hp' (ContinuousMap.fst.comp ρ) w' b) =
      mfSimplexCast (plugK_same (plugK g.k a N) b L) (w b) := by
    apply sval_injective
    rw [sval_cast, sval_cast, sval_plugOld_ne _ _ _ _ _ hab.symm]
    exact (hw b).symm
  have hw2 : plugOld g.k a hp (ContinuousMap.fst.comp ρ)
        (plugOld (plugK g.k a N) b hq' (ContinuousMap.fst.comp ρ') w) =
      plugOld g.k b hq (ContinuousMap.fst.comp ρ')
        (plugOld (plugK g.k b L) a hp' (ContinuousMap.fst.comp ρ) w') := by
    funext c
    apply sval_injective
    by_cases h : c = a
    · subst h
      rw [sval_plugOld_same, sval_plugOld_ne _ _ _ _ _ hab, sval_plugOld_same, ha]
    · by_cases h' : c = b
      · subst h'
        rw [sval_plugOld_ne _ _ _ _ _ h, sval_plugOld_same, sval_plugOld_same, hb']
      · rw [sval_plugOld_ne _ _ _ _ _ h, sval_plugOld_ne _ _ _ _ _ h',
          sval_plugOld_ne _ _ _ _ _ h', sval_plugOld_ne _ _ _ _ _ h]
        exact hw c
  show ((g.f (u, plugOld g.k a hp (ContinuousMap.fst.comp ρ)
            (plugOld (plugK g.k a N) b hq' (ContinuousMap.fst.comp ρ') w)),
          (ρ' (toPt L (mfSimplexCast _ (w b)))).2),
        (ρ (toPt N (mfSimplexCast _
          (plugOld (plugK g.k a N) b hq' (ContinuousMap.fst.comp ρ') w a)))).2) =
    ((g.f (u, plugOld g.k b hq (ContinuousMap.fst.comp ρ')
            (plugOld (plugK g.k b L) a hp' (ContinuousMap.fst.comp ρ) w')),
          (ρ' (toPt L (mfSimplexCast _
            (plugOld (plugK g.k b L) a hp' (ContinuousMap.fst.comp ρ) w' b)))).2),
        (ρ (toPt N (mfSimplexCast _ (w' a)))).2)
  rw [hw2, ha, hb']

theorem crossSign_exchange (k : A →₀ ℕ) {a b : A} (hab : a ≠ b) (p q m r : ℕ) (hp : k a = p)
    (hq : k b = q) :
    crossSign k a m * crossSign (plugK k a (p + m)) b r =
      (-1) ^ (m * r) * (crossSign k b r * crossSign (plugK k b (q + r)) a m) := by
  have h1 := atLeast_plugK k a (p + m) b
  have h2 := atLeast_plugK k b (q + r) a
  rw [hp] at h1
  rw [hq] at h2
  unfold crossSign
  rw [← pow_add, ← pow_add, ← pow_add]
  rcases lt_or_gt_of_ne hab with h | h
  · simp only [h.le, not_le.2 h, if_true, if_false] at h1 h2
    have e1 : atLeast (plugK k a (p + m)) b = atLeast k b := by omega
    have e2 : atLeast (plugK k b (q + r)) a = atLeast k a + r := by omega
    rw [e1, e2]
    refine (pow_even_shift (z := m * r) ?_).symm
    ring
  · simp only [h.le, not_le.2 h, if_true, if_false] at h1 h2
    have e1 : atLeast (plugK k a (p + m)) b = atLeast k b + m := by omega
    have e2 : atLeast (plugK k b (q + r)) a = atLeast k a := by omega
    rw [e1, e2]
    refine congrArg _ ?_
    ring

/-- The double product of a generator, as a sum over the two sets of shuffles. -/
theorem augmentedCross_cross_augGen {E₁ E₂ : Type} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {a b : A} (hab : a ≠ b) (n M : ℕ) {m r : ℕ} (σ : C(Pt m, E₁)) (σ' : C(Pt r, E₂))
    (g : AugmentedGen Y A X) (hg : AugmentedGen.degree Y A g = n) (x : AugmentedOr Y A X g) :
    augmentedCross b (n + m) M (HA.SmallChains.single ℤ σ' 1)
        (augmentedCross a n (n + m) (HA.SmallChains.single ℤ σ 1) (augGen n g x)) =
      (crossSign g.k a m * crossSign (plugK g.k a (g.k a + m)) b r) •
        ∑ π : HA.LatticePath (g.k a) m, ∑ π' : HA.LatticePath (g.k b) r,
          ((-1 : ℤ) ^ π.invCount * (-1) ^ π'.invCount) •
            augGen M (plugGen b (plugGen a g rfl
                (HA.shuffleSimplex π (ContinuousMap.id (Pt (g.k a))) σ))
              (plugK_ne g.k a (g.k a + m) hab.symm)
              (HA.shuffleSimplex π' (ContinuousMap.id (Pt (g.k b))) σ')) x := by
  have h1 : augmentedCross a n (n + m) (HA.SmallChains.single ℤ σ 1) (augGen n g x) =
      crossSign g.k a m • ∑ π : HA.LatticePath (g.k a) m, (-1 : ℤ) ^ π.invCount •
        augGen (n + m) (plugGen a g rfl
          (HA.shuffleSimplex π (ContinuousMap.id (Pt (g.k a))) σ)) x := by
    rw [augmentedCross_augGen a _ _ _ g hg]
    unfold crossGen
    rw [LinearMap.smul_apply, LinearMap.comp_apply, ezChain_single (g.k a) m, map_sum,
      LinearMap.smul_apply, LinearMap.sum_apply]
    refine congrArg (fun z : augmentedChain Y A (X × E₁) (n + m) => crossSign g.k a m • z)
      (Finset.sum_congr rfl fun π _ => ?_)
    rw [map_smul, LinearMap.smul_apply]
    exact congrArg _ (plug_single a (n + m) g rfl _ x)
  rw [h1, map_smul, map_sum, mul_smul]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hd : AugmentedGen.degree Y A (plugGen a g rfl
      (HA.shuffleSimplex π (ContinuousMap.id (Pt (g.k a))) σ)) = n + m := by
    have := degree_plugGen a g rfl (HA.shuffleSimplex π (ContinuousMap.id (Pt (g.k a))) σ)
    omega
  have h2 := crossGen_eq (A := A) b M (plugGen a g rfl
      (HA.shuffleSimplex π (ContinuousMap.id (Pt (g.k a))) σ))
    (plugK_ne g.k a (g.k a + m) hab.symm) (HA.SmallChains.single ℤ σ' 1)
  rw [map_smul, augmentedCross_augGen b _ _ _ _ hd, h2, LinearMap.smul_apply,
    ezChain_single (g.k b) r, map_sum, LinearMap.sum_apply]
  rw [show (crossSign (plugGen a g rfl (HA.shuffleSimplex π (ContinuousMap.id (Pt (g.k a))) σ)).k
      b r) = crossSign (plugK g.k a (g.k a + m)) b r from rfl]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun π' _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  erw [plug_single]
  simp only [smul_smul]
  refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A ((X × E₁) × E₂) M) => c • v) ?_ rfl
  ring

/-- Identities that are bilinear in two singular chains are checked on simplices. -/
private theorem chains_bilinear_ext {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {m r : ℕ} {V₁ V₂ V₃ V₄ V₅ : Type} [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [AddCommGroup V₄] [AddCommGroup V₅]
    (C : HA.singularChain ℤ E m →ₗ[ℤ] (V₁ →ₗ[ℤ] V₂))
    (C' : HA.singularChain ℤ F r →ₗ[ℤ] (V₂ →ₗ[ℤ] V₃)) (P : V₃ →ₗ[ℤ] V₄)
    (D' : HA.singularChain ℤ F r →ₗ[ℤ] (V₁ →ₗ[ℤ] V₅))
    (D : HA.singularChain ℤ E m →ₗ[ℤ] (V₅ →ₗ[ℤ] V₄)) (s : ℤ) (c : V₁)
    (h : ∀ (σ : C(Pt m, E)) (σ' : C(Pt r, F)),
      P (C' (HA.SmallChains.single ℤ σ' 1) (C (HA.SmallChains.single ℤ σ 1) c)) =
        s • D (HA.SmallChains.single ℤ σ 1) (D' (HA.SmallChains.single ℤ σ' 1) c))
    (τ : HA.singularChain ℤ E m) (τ' : HA.singularChain ℤ F r) :
    P (C' τ' (C τ c)) = s • D τ (D' τ' c) := by
  have h1 : ∀ σ : C(Pt m, E),
      P (C' τ' (C (HA.SmallChains.single ℤ σ 1) c)) =
        s • D (HA.SmallChains.single ℤ σ 1) (D' τ' c) := by
    intro σ
    refine HA.SmallChains.chain_induction ℤ r (P := fun τ' : HA.singularChain ℤ F r =>
      P (C' τ' (C (HA.SmallChains.single ℤ σ 1) c)) =
        s • D (HA.SmallChains.single ℤ σ 1) (D' τ' c)) ?_ ?_ ?_ τ'
    · simp only [map_zero, LinearMap.zero_apply, smul_zero]
    · intro x y hx hy
      simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
    · intro σ' z
      rw [HA.SmallChains.single_eq_smul]
      simp only [map_smul, LinearMap.smul_apply, h σ σ']
      exact smul_comm _ _ _
  refine HA.SmallChains.chain_induction ℤ m (P := fun τ : HA.singularChain ℤ E m =>
    P (C' τ' (C τ c)) = s • D τ (D' τ' c)) ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
  · intro σ z
    rw [HA.SmallChains.single_eq_smul]
    simp only [map_smul, LinearMap.smul_apply, h1 σ]
    exact smul_comm _ _ _

theorem augmentedCross_exchange_single {a b : A} (hab : a ≠ b) (n M : ℕ) {m r : ℕ}
    (σ : C(Pt m, E)) (σ' : C(Pt r, F)) (c : augmentedChain Y A X n) :
    augmentedPush Y Y A ((X × E) × F) ((X × F) × E) (FaceIndex.Hom.id Y.toFaceIndex)
        (exchangeFactors (X := X) (E := E) (F := F)) M
        (augmentedCross b (n + m) M (HA.SmallChains.single ℤ σ' 1)
          (augmentedCross a n (n + m) (HA.SmallChains.single ℤ σ 1) c)) =
      (-1 : ℤ) ^ (m * r) • augmentedCross a (n + r) M (HA.SmallChains.single ℤ σ 1)
        (augmentedCross b n (n + r) (HA.SmallChains.single ℤ σ' 1) c) := by
  have key : ((augmentedPush Y Y A ((X × E) × F) ((X × F) × E) (FaceIndex.Hom.id Y.toFaceIndex)
          (exchangeFactors (X := X) (E := E) (F := F)) M).comp
        (augmentedCross (X := X × E) (E := F) b (n + m) M (HA.SmallChains.single ℤ σ' 1))).comp
          (augmentedCross (X := X) (E := E) a n (n + m) (HA.SmallChains.single ℤ σ 1)) =
        (-1 : ℤ) ^ (m * r) • (augmentedCross (X := X × F) (E := E) a (n + r) M
            (HA.SmallChains.single ℤ σ 1)).comp
          (augmentedCross (X := X) (E := F) b n (n + r) (HA.SmallChains.single ℤ σ' 1)) := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      augmentedCross_cross_augGen hab n M σ σ' g hg x,
      augmentedCross_cross_augGen hab.symm n M σ' σ g hg x,
      crossSign_exchange g.k hab (g.k a) (g.k b) m r rfl rfl, map_smul, mul_smul]
    refine congrArg (fun z : augmentedChain Y A ((X × F) × E) M => (-1 : ℤ) ^ (m * r) • z)
      (congrArg (fun z : augmentedChain Y A ((X × F) × E) M =>
        (crossSign g.k b r * crossSign (plugK g.k b (g.k b + r)) a m) • z) ?_)
    rw [map_sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π' _ => Finset.sum_congr rfl fun π _ => ?_
    rw [map_smul, mul_comm ((-1 : ℤ) ^ π.invCount)]
    refine congrArg (fun z : augmentedChain Y A ((X × F) × E) M =>
      ((-1 : ℤ) ^ π'.invCount * (-1) ^ π.invCount) • z) ?_
    exact augGen_plug_comm M hab g rfl rfl _ _ _ _ x
  exact LinearMap.congr_fun key c

/-- **Exchange of the products at two different indices.** -/
theorem augmentedCross_exchange {a b : A} (hab : a ≠ b) (n M : ℕ) {m r : ℕ}
    (τ : HA.singularChain ℤ E m) (τ' : HA.singularChain ℤ F r) (c : augmentedChain Y A X n) :
    augmentedPush Y Y A ((X × E) × F) ((X × F) × E) (FaceIndex.Hom.id Y.toFaceIndex)
        (exchangeFactors (X := X) (E := E) (F := F)) M
        (augmentedCross (X := X × E) (E := F) b (n + m) M τ'
          (augmentedCross (X := X) (E := E) a n (n + m) τ c)) =
      (-1 : ℤ) ^ (m * r) • augmentedCross (X := X × F) (E := E) a (n + r) M τ
        (augmentedCross (X := X) (E := F) b n (n + r) τ' c) :=
  chains_bilinear_ext (augmentedCross (X := X) (E := E) a n (n + m))
    (augmentedCross (X := X × E) (E := F) b (n + m) M)
    (augmentedPush Y Y A ((X × E) × F) ((X × F) × E) (FaceIndex.Hom.id Y.toFaceIndex)
      (exchangeFactors (X := X) (E := E) (F := F)) M)
    (augmentedCross (X := X) (E := F) b n (n + r))
    (augmentedCross (X := X × F) (E := E) a (n + r) M) _ c
    (fun σ σ' => augmentedCross_exchange_single hab n M σ σ' c) τ τ'

end Exchange

end ImplicitAtlas.Full.EQ.MFChainOps

end
