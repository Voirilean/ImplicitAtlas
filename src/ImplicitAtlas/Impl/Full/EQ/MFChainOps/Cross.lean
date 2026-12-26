import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Plug

/-!
# The index-wise Eilenberg–Zilber product (Pardon §8.7.3, Remark 4.2.2)

For a generator `g` of the augmented chains, an index `a` and a singular chain `τ` of `E`,
`augmentedCross a n N τ` subdivides `Δ^{k_a} × Δ^m` into `(k_a + m)`-simplices by shuffles and
puts the result into the factor at `a`.

Sign: `(-1)^(m · Σ_{b ≥ a} k_b)` times the shuffle sign `(-1)^(invCount)` of
`HA.shuffleChain`.  The first factor is `(-1)^(m · Σ_{b > a} k_b)`, which moves the simplex of `E`
past the later factors, times `(-1)^(m · k_a)`, which turns `HA.shuffleChain` into the
Eilenberg–Zilber map satisfying the usual Leibniz rule.

With `∂` the vertical plus the horizontal differential, `c` of degree `n` and `τ` of degree `m`:
`∂(c ×_a τ) = ∂c ×_a τ + (-1)^n c ×_a ∂τ`.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical
open ImplicitAtlas.Full.HA.SmallChains (Pt)

/-! ### Signs -/

section Signs

variable {A : Type} [LinearOrder A]

/-- `Σ_{c < b} k_c`. -/
def below (k : A →₀ ℕ) (b : A) : ℕ := (k.support.filter fun c => c < b).sum fun c => k c

/-- `Σ_{c ≥ a} k_c`. -/
def atLeast (k : A →₀ ℕ) (a : A) : ℕ := (k.support.filter fun c => a ≤ c).sum fun c => k c

/-- The sign of the product with an `m`-simplex at the index `a`. -/
def crossSign (k : A →₀ ℕ) (a : A) (m : ℕ) : ℤ := (-1) ^ (m * atLeast k a)

theorem below_eq (k : A →₀ ℕ) (b : A) :
    below k b = k.sum (fun c n => (if c < b then 1 else 0) * n) := by
  unfold below Finsupp.sum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ite_mul, one_mul, zero_mul]

theorem atLeast_eq (k : A →₀ ℕ) (a : A) :
    atLeast k a = k.sum (fun c n => (if a ≤ c then 1 else 0) * n) := by
  unfold atLeast Finsupp.sum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ite_mul, one_mul, zero_mul]

theorem below_plugK (k : A →₀ ℕ) (a : A) (N : ℕ) (b : A) :
    below (plugK k a N) b + (if a < b then k a else 0) =
      below k b + (if a < b then N else 0) := by
  have h := sum_plugK_mul k a N (fun c => if c < b then 1 else 0)
  rw [below_eq, below_eq]
  simpa only [ite_mul, one_mul, zero_mul] using h

theorem atLeast_plugK (k : A →₀ ℕ) (a : A) (N : ℕ) (b : A) :
    atLeast (plugK k a N) b + (if b ≤ a then k a else 0) =
      atLeast k b + (if b ≤ a then N else 0) := by
  have h := sum_plugK_mul k a N (fun c => if b ≤ c then 1 else 0)
  rw [atLeast_eq, atLeast_eq]
  simpa only [ite_mul, one_mul, zero_mul] using h

theorem below_add_atLeast (k : A →₀ ℕ) (a : A) :
    below k a + atLeast k a = k.sum (fun _ n => n) := by
  unfold below atLeast Finsupp.sum
  rw [← Finset.sum_filter_add_sum_filter_not k.support (fun c => c < a)]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun c _ => not_lt.symm) fun _ _ => rfl

theorem atLeast_augDec_ne (k : A →₀ ℕ) (a b : A) (h : b ≠ a) (hb : 0 < k b) :
    atLeast (augDec k b) a + (if a < b then 1 else 0) = atLeast k a := by
  have h1 := atLeast_plugK k b (k b - 1) a
  have e : augDec k b = plugK k b (k b - 1) := rfl
  rw [e]
  have h2 : (a ≤ b) ↔ (a < b) := ⟨fun h' => lt_of_le_of_ne h' (Ne.symm h), le_of_lt⟩
  simp only [h2] at h1
  split_ifs at h1 ⊢ <;> omega

theorem atLeast_augDec_same (k : A →₀ ℕ) (a : A) (ha : 0 < k a) :
    atLeast (augDec k a) a + 1 = atLeast k a := by
  have h1 := atLeast_plugK k a (k a - 1) a
  have e : augDec k a = plugK k a (k a - 1) := rfl
  rw [e]
  simp only [le_refl, if_true] at h1
  omega

theorem pow_even_shift {x y z : ℕ} (h : x = y + 2 * z) : (-1 : ℤ) ^ x = (-1) ^ y := by
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem crossSign_other (k : A →₀ ℕ) (a b : A) (hba : b ≠ a) (hb : 0 < k b) (m p : ℕ) :
    crossSign k a m * (-1) ^ (if a < b then p + m + p else 0) = crossSign (augDec k b) a m := by
  unfold crossSign
  have h := atLeast_augDec_ne k a b hba hb
  rw [← pow_add]
  split_ifs at h ⊢ with hab
  · refine pow_even_shift (z := m + p) ?_
    rw [← h]
    ring
  · rw [add_zero, ← h, add_zero]

theorem hsign_eq {I : Type} (Y : MFSet I) (i : I) (k : A →₀ ℕ) (a : A) (j : ℕ) :
    hsign Y i k a j = (-1) ^ ((Y.toFaceIndex.obj i).topDim + below k a + j) := rfl

theorem hsign_plugK {I : Type} (Y : MFSet I) (i : I) (k : A →₀ ℕ) (a b : A) {p : ℕ} (N : ℕ)
    (hp : k a = p) (j : ℕ) :
    hsign Y i (plugK k a N) b j = (-1) ^ (if a < b then N + p else 0) * hsign Y i k b j := by
  rw [hsign_eq, hsign_eq, ← pow_add]
  have h := below_plugK k a N b
  rw [hp] at h
  split_ifs at h ⊢ with hab
  · exact (pow_even_shift (z := p) (by omega)).symm
  · rw [zero_add]
    congr 1
    omega

end Signs

/-! ### Shuffle chains with the identity simplex -/

section Shuffles

variable {E : Type} [TopologicalSpace E]

/-- The identity simplex of `Δ^p` as a singular chain. -/
def iotaChain (p : ℕ) : HA.singularChain ℤ (Pt p) p :=
  HA.SmallChains.single ℤ (ContinuousMap.id (Pt p)) 1

/-- The Eilenberg–Zilber subdivision of `Δ^p × τ`, up to the sign `(-1)^(p·m)`. -/
def ezChain (p m : ℕ) : HA.singularChain ℤ E m →ₗ[ℤ] HA.singularChain ℤ (Pt p × E) (p + m) :=
  HA.shuffleChain ℤ p m (iotaChain p)

theorem push_id (m : ℕ) (τ : HA.singularChain ℤ E m) :
    HA.SmallChains.push ℤ m (ContinuousMap.id E) τ = τ := by
  have h : HA.SmallChains.push ℤ m (ContinuousMap.id E) = LinearMap.id :=
    chain_hom_ext _ _ fun σ => by
      rw [HA.SmallChains.push_single, ContinuousMap.id_comp, LinearMap.id_apply]
  rw [h, LinearMap.id_apply]

theorem push_iotaChain {p q : ℕ} (f : C(Pt p, Pt q)) :
    HA.SmallChains.push ℤ p f (iotaChain p) = HA.SmallChains.single ℤ f 1 := by
  unfold iotaChain
  rw [HA.SmallChains.push_single, ContinuousMap.comp_id]

theorem push_prod_ezChain {E' : Type} [TopologicalSpace E'] (p m : ℕ) (ε : C(E, E'))
    (τ : HA.singularChain ℤ E m) :
    HA.SmallChains.push ℤ (p + m) ((ContinuousMap.id (Pt p)).prodMap ε) (ezChain p m τ) =
      ezChain p m (HA.SmallChains.push ℤ m ε τ) := by
  unfold ezChain
  rw [ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.shuffleChain_push, push_id]

theorem push_coface_ezChain (p m : ℕ) (j : Fin (p + 2)) (τ : HA.singularChain ℤ E m) :
    HA.SmallChains.push ℤ (p + m) ((HA.SmallChains.coface p j).prodMap (ContinuousMap.id E))
        (ezChain p m τ) =
      HA.shuffleChain ℤ p m (HA.SmallChains.single ℤ (HA.SmallChains.coface p j) 1) τ := by
  unfold ezChain
  rw [ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.shuffleChain_push, push_iotaChain, push_id]

theorem shuffle_bd_iota (p m : ℕ) (τ : HA.singularChain ℤ E m) :
    HA.shuffleChain ℤ p m (HA.SmallChains.bd ℤ p (iotaChain (p + 1))) τ =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
        HA.shuffleChain ℤ p m (HA.SmallChains.single ℤ (HA.SmallChains.coface p j) 1) τ := by
  unfold iotaChain
  rw [HA.SmallChains.bd_single, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousMap.id_comp, map_smul, LinearMap.smul_apply]

end Shuffles

/-! ### The horizontal differential of `plug` -/

section Horizontal

variable {I : Type} {Y : MFSet I} {A X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  [LinearOrder A]

/-- The faces of the factors other than `a`. -/
def plugOther (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p : ℕ} (hp : g.k a = p) (N : ℕ) :
    HA.singularChain ℤ (Pt p × E) N →ₗ[ℤ]
      (AugmentedOr Y A X g →ₗ[ℤ] augmentedChain Y A (X × E) n) :=
  ∑ b ∈ g.k.support.erase a, ∑ j : Fin (g.k b + 1),
    if h : b ≠ a ∧ 0 < g.k b then
      ((-1 : ℤ) ^ (if a < b then N + p else 0) * hsign Y g.i g.k b j.val) •
        plug (E := E) (N := N) a n (hface g b h.2 j) (hface_k hp h.1 h.2 j)
    else 0

theorem sum_hface_plug_same (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p L : ℕ} (hp : g.k a = p)
    (ρ₀ : C(Pt (L + 1), Pt p × E)) (x : AugmentedOr Y A X g) :
    (∑ j : Fin ((plugGen a g hp ρ₀).k a + 1),
      if ha : 0 < (plugGen a g hp ρ₀).k a then
        hsign Y g.i (plugGen a g hp ρ₀).k a j.val •
          augGen n (hface (plugGen a g hp ρ₀) a ha j) x
      else 0) =
      (-1 : ℤ) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a) •
        plug a n g hp (HA.SmallChains.bd ℤ L (HA.SmallChains.single ℤ ρ₀ 1)) x := by
  have hk : (plugGen a g hp ρ₀).k a = L + 1 := plugK_same _ _ _
  rw [HA.SmallChains.bd_single, map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (finCongr (by rw [hk])) _ _ fun j => ?_
  have ha : 0 < (plugGen a g hp ρ₀).k a := by
    rw [hk]
    omega
  erw [dif_pos ha, augGen_hface_plug_same n a g hp ρ₀ ha j (finCongr (by rw [hk]) j) rfl]
  rw [map_smul, LinearMap.smul_apply, plug_single, smul_smul]
  refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A (X × E) n) => c • v) ?_ rfl
  show hsign Y g.i (plugK g.k a (L + 1)) a j.val =
    (-1) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a) * (-1) ^ (j.val)
  have h := below_plugK g.k a (L + 1) a
  simp only [lt_irrefl, if_false, add_zero] at h
  rw [hsign_eq, h, ← pow_add]

theorem sum_hface_plug_other (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p)
    (ρ₀ : C(Pt N, Pt p × E)) {b : A} (hba : b ≠ a) (x : AugmentedOr Y A X g) :
    (∑ j : Fin ((plugGen a g hp ρ₀).k b + 1),
      if hb : 0 < (plugGen a g hp ρ₀).k b then
        hsign Y g.i (plugGen a g hp ρ₀).k b j.val •
          augGen n (hface (plugGen a g hp ρ₀) b hb j) x
      else 0) =
      ∑ j : Fin (g.k b + 1), if h : b ≠ a ∧ 0 < g.k b then
        ((-1 : ℤ) ^ (if a < b then N + p else 0) * hsign Y g.i g.k b j.val) •
          plug a n (hface g b h.2 j) (hface_k hp h.1 h.2 j) (HA.SmallChains.single ℤ ρ₀ 1) x
      else 0 := by
  have hk : (plugGen a g hp ρ₀).k b = g.k b := plugK_ne _ _ _ hba
  refine Fintype.sum_equiv (finCongr (by rw [hk])) _ _ fun j => ?_
  by_cases hb : 0 < g.k b
  · have hb' : 0 < (plugGen a g hp ρ₀).k b := by
      rw [hk]
      exact hb
    rw [dif_pos hb', dif_pos (And.intro hba hb),
      augGen_hface_plug_ne n a g hp ρ₀ hba hb' j hb (finCongr (by rw [hk]) j) rfl]
    rw [plug_single]
    refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A (X × E) n) => c • v) ?_ rfl
    exact hsign_plugK Y g.i g.k a b N hp j.val
  · have hb' : ¬ 0 < (plugGen a g hp ρ₀).k b := by
      rw [hk]
      exact hb
    rw [dif_neg hb', dif_neg (fun h => hb h.2)]

theorem horizDiff_plug_succ (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p L : ℕ} (hp : g.k a = p)
    (ρ : HA.singularChain ℤ (Pt p × E) (L + 1)) (x : AugmentedOr Y A X g) :
    augmentedHorizDiff Y A (X × E) n (plug a (n + 1) g hp ρ x) =
      (-1 : ℤ) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a) •
          plug a n g hp (HA.SmallChains.bd ℤ L ρ) x +
        plugOther a n g hp (L + 1) ρ x := by
  have key := chain_hom_ext
    ((augmentedHorizDiff Y A (X × E) n).comp ((plug a (n + 1) g hp (N := L + 1)).flip x))
    ((-1 : ℤ) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a) •
        ((plug a n g hp).flip x).comp (HA.SmallChains.bd ℤ L) +
      (plugOther a n g hp (L + 1)).flip x) (fun ρ₀ => ?_)
  · exact LinearMap.congr_fun key ρ
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply,
    LinearMap.smul_apply]
  rw [plug_single, augmentedHorizDiff_augGen]
  change (∑ b ∈ (plugK g.k a (L + 1)).support, ∑ j : Fin ((plugGen a g hp ρ₀).k b + 1),
    if hb : 0 < (plugGen a g hp ρ₀).k b then
      hsign Y g.i (plugGen a g hp ρ₀).k b j.val •
        augGen n (hface (plugGen a g hp ρ₀) b hb j) x
    else 0) = _
  have hsupp : (plugK g.k a (L + 1)).support = insert a (g.k.support.erase a) := by
    convert support_plugK g.k a (Nat.succ_ne_zero L)
  have hnot : a ∉ g.k.support.erase a := fun h => (Finset.mem_erase.1 h).1 rfl
  rw [hsupp, Finset.sum_insert hnot, sum_hface_plug_same a n g hp ρ₀ x]
  congr 1
  unfold plugOther
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [sum_hface_plug_other a n g hp ρ₀ (Finset.mem_erase.1 hb).1 x]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

theorem horizDiff_plug_zero (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p : ℕ} (hp : g.k a = p)
    (ρ : HA.singularChain ℤ (Pt p × E) 0) (x : AugmentedOr Y A X g) :
    augmentedHorizDiff Y A (X × E) n (plug a (n + 1) g hp ρ x) = plugOther a n g hp 0 ρ x := by
  have key := chain_hom_ext
    ((augmentedHorizDiff Y A (X × E) n).comp ((plug a (n + 1) g hp (N := 0)).flip x))
    ((plugOther a n g hp 0).flip x) (fun ρ₀ => ?_)
  · exact LinearMap.congr_fun key ρ
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [plug_single, augmentedHorizDiff_augGen]
  change (∑ b ∈ (plugK g.k a 0).support, ∑ j : Fin ((plugGen a g hp ρ₀).k b + 1),
    if hb : 0 < (plugGen a g hp ρ₀).k b then
      hsign Y g.i (plugGen a g hp ρ₀).k b j.val •
        augGen n (hface (plugGen a g hp ρ₀) b hb j) x
    else 0) = _
  have hsupp : (plugK g.k a 0).support = g.k.support.erase a := by
    convert support_plugK_zero g.k a
  rw [hsupp]
  unfold plugOther
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [sum_hface_plug_other a n g hp ρ₀ (Finset.mem_erase.1 hb).1 x]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

theorem plug_push_coface (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p + 1)
    (j : Fin (p + 2)) (ha : 0 < g.k a) (j' : Fin (g.k a + 1)) (hj : j'.val = j.val)
    (hp' : (hface g a ha j').k a = p) (ρ : HA.singularChain ℤ (Pt p × E) N)
    (x : AugmentedOr Y A X g) :
    plug a n g hp (HA.SmallChains.push ℤ N
        ((HA.SmallChains.coface p j).prodMap (ContinuousMap.id E)) ρ) x =
      plug a n (hface g a ha j') hp' ρ x := by
  have key := chain_hom_ext
    (((plug a n g hp).flip x).comp (HA.SmallChains.push ℤ N
      ((HA.SmallChains.coface p j).prodMap (ContinuousMap.id E))))
    ((plug a n (hface g a ha j') hp').flip x) (fun ρ₀ => ?_)
  · exact LinearMap.congr_fun key ρ
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [HA.SmallChains.push_single]
  erw [plug_single, plug_single]
  exact augGen_plug_coface n a g hp ρ₀ j ha j' hj hp' x

/-! ### The product on generators -/

/-- The product of the generator `g` with singular chains of `E` at the index `a`. -/
def crossGen (a : A) (n : ℕ) (g : AugmentedGen Y A X) {m : ℕ} :
    HA.singularChain ℤ E m →ₗ[ℤ] (AugmentedOr Y A X g →ₗ[ℤ] augmentedChain Y A (X × E) n) :=
  crossSign g.k a m • (plug (E := E) (N := g.k a + m) a n g rfl).comp (ezChain (g.k a) m)

theorem crossGen_eq (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p : ℕ} (hp : g.k a = p) {m : ℕ}
    (τ : HA.singularChain ℤ E m) :
    crossGen a n g τ = crossSign g.k a m • plug a n g hp (ezChain p m τ) := by
  subst hp
  rfl

/-- The faces of the factors other than `a` in the product. -/
theorem crossSign_plugOther (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p : ℕ} (hp : g.k a = p)
    {m : ℕ} (τ : HA.singularChain ℤ E m) (x : AugmentedOr Y A X g) :
    crossSign g.k a m • plugOther a n g hp (p + m) (ezChain p m τ) x =
      ∑ b ∈ g.k.support.erase a, ∑ j : Fin (g.k b + 1), if hb : 0 < g.k b then
        hsign Y g.i g.k b j.val • crossGen a n (hface g b hb j) τ x else 0 := by
  unfold plugOther
  simp only [LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun j _ => ?_
  have hba := (Finset.mem_erase.1 hb).1
  by_cases h0 : 0 < g.k b
  · rw [dif_pos (And.intro hba h0), dif_pos h0,
      crossGen_eq a n (hface g b h0 j) (hface_k hp hba h0 j)]
    simp only [LinearMap.smul_apply]
    erw [smul_smul, smul_smul]
    refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A (X × E) n) => c • v) ?_ rfl
    have hs := crossSign_other g.k a b hba h0 m p
    show crossSign g.k a m * ((-1) ^ (if a < b then p + m + p else 0) *
        hsign Y g.i g.k b j.val) = hsign Y g.i g.k b j.val * crossSign (augDec g.k b) a m
    rw [← hs]
    ring
  · rw [dif_neg (fun h => h0 h.2), dif_neg h0]
    simp

/-- The boundary of the subdivision of `Δ^{p+1} × τ`, after substitution. -/
theorem plug_bd_ez (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p : ℕ} (hp : g.k a = p + 1) (m : ℕ)
    (τ : HA.singularChain ℤ E (m + 1)) (x : AugmentedOr Y A X g) :
    plug a n g hp (HA.SmallChains.bd ℤ (p + 1 + m) (ezChain (p + 1) (m + 1) τ)) x =
      (-1 : ℤ) ^ (m + 1) • plug a n g hp
          (HA.shuffleChain ℤ p (m + 1) (HA.SmallChains.bd ℤ p (iotaChain (p + 1))) τ) x +
        plug a n g hp
          (HA.shuffleChain ℤ (p + 1) m (iotaChain (p + 1)) (HA.SmallChains.bd ℤ m τ)) x := by
  have hbd := ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.shuffleChain_bd ℤ p m
    (iotaChain (p + 1)) τ
  refine (congrArg (fun ρ => plug a n g hp ρ x) hbd).trans ?_
  have hc : p + (m + 1) = p + 1 + m := by omega
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    plug_cast a n g hp hc]

private theorem sum_support_split (g : AugmentedGen Y A X) (a : A) {M : Type} [AddCommMonoid M]
    (F : A → M) (h0 : g.k a = 0 → F a = 0) :
    ∑ b ∈ g.k.support, F b = F a + ∑ b ∈ g.k.support.erase a, F b := by
  by_cases h : a ∈ g.k.support
  · exact (Finset.add_sum_erase _ _ h).symm
  · rw [Finset.erase_eq_of_not_mem h, h0 (Finsupp.not_mem_support_iff.1 h), zero_add]

theorem horizDiff_crossGen_succ (a : A) (n : ℕ) (g : AugmentedGen Y A X) {m : ℕ}
    (τ : HA.singularChain ℤ E (m + 1)) (x : AugmentedOr Y A X g) :
    augmentedHorizDiff Y A (X × E) n (crossGen a (n + 1) g τ x) =
      (∑ b ∈ g.k.support, ∑ j : Fin (g.k b + 1), if hb : 0 < g.k b then
          hsign Y g.i g.k b j.val • crossGen a n (hface g b hb j) τ x else 0) +
        (-1 : ℤ) ^ (AugmentedGen.degree Y A g) •
          crossGen a n g (HA.SmallChains.bd ℤ m τ) x := by
  obtain ⟨p, hp⟩ : ∃ p, g.k a = p := ⟨_, rfl⟩
  rw [sum_support_split g a _ (fun h => Finset.sum_eq_zero fun j _ => dif_neg (by omega)),
    ← crossSign_plugOther a n g hp τ x, crossGen_eq a (n + 1) g hp,
    crossGen_eq a n g hp, LinearMap.smul_apply, map_smul]
  have hL := horizDiff_plug_succ a n g hp (L := p + m) (ezChain p (m + 1) τ) x
  erw [hL]
  rw [smul_add]
  refine Eq.trans ?_ (add_right_comm _ _ _).symm
  refine congrArg (· + _) ?_
  have hd : AugmentedGen.degree Y A g =
      (Y.toFaceIndex.obj g.i).topDim + below g.k a + atLeast g.k a := by
    unfold AugmentedGen.degree augmentedDegree
    rw [← below_add_atLeast g.k a]
    omega
  rw [LinearMap.smul_apply]
  cases p with
  | zero =>
      rw [Finset.sum_eq_zero (fun j _ => dif_neg (by omega))]
      refine Eq.trans ?_ (zero_add _).symm
      have hbd : HA.SmallChains.bd ℤ (0 + m) (ezChain 0 (m + 1) τ) =
          ezChain 0 m (HA.SmallChains.bd ℤ m τ) :=
        ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.shuffleChain_bd_zero_left ℤ m (iotaChain 0) τ
      rw [hbd, smul_smul, smul_smul]
      refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A (X × E) n) => c • v) ?_ rfl
      unfold crossSign
      rw [hd, ← pow_add, ← pow_add]
      congr 1
      ring
  | succ p' =>
      rw [plug_bd_ez a n g hp m τ x, smul_add, smul_add]
      have ha : 0 < g.k a := by omega
      refine congrArg₂ (· + ·) ?_ ?_
      swap
      · rw [smul_smul, smul_smul]
        refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A (X × E) n) => c • v) ?_ rfl
        unfold crossSign
        rw [hd, ← pow_add, ← pow_add]
        congr 1
        ring
      rw [shuffle_bd_iota p' (m + 1) τ, map_sum, LinearMap.sum_apply, Finset.smul_sum,
        Finset.smul_sum, Finset.smul_sum]
      symm
      refine Fintype.sum_equiv (finCongr (by omega : g.k a + 1 = p' + 2)) _ _ fun j => ?_
      have hp'' : (hface g a ha j).k a = p' := by
        show augDec g.k a a = p'
        rw [augDec_same]
        omega
      rw [dif_pos ha, crossGen_eq a n (hface g a ha j) hp'', LinearMap.smul_apply]
      rw [← plug_push_coface a n g hp (finCongr (by omega : g.k a + 1 = p' + 2) j) ha j rfl hp''
          (ezChain p' (m + 1) τ) x,
        push_coface_ezChain p' (m + 1) (finCongr (by omega : g.k a + 1 = p' + 2) j) τ,
        map_smul, LinearMap.smul_apply]
      simp only [smul_smul]
      refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A (X × E) n) => c • v) ?_ rfl
      show hsign Y g.i g.k a j.val * crossSign (augDec g.k a) a (m + 1) =
        crossSign g.k a (m + 1) * ((-1) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a) *
          ((-1) ^ (m + 1) * (-1) ^ (j.val)))
      have hS := atLeast_augDec_same g.k a ha
      unfold crossSign
      rw [hsign_eq, ← hS]
      simp only [← pow_add]
      symm
      refine pow_even_shift (z := m + 1) ?_
      ring

theorem horizDiff_crossGen_zero (a : A) (n : ℕ) (g : AugmentedGen Y A X)
    (τ : HA.singularChain ℤ E 0) (x : AugmentedOr Y A X g) :
    augmentedHorizDiff Y A (X × E) n (crossGen a (n + 1) g τ x) =
      ∑ b ∈ g.k.support, ∑ j : Fin (g.k b + 1), if hb : 0 < g.k b then
        hsign Y g.i g.k b j.val • crossGen a n (hface g b hb j) τ x else 0 := by
  obtain ⟨p, hp⟩ : ∃ p, g.k a = p := ⟨_, rfl⟩
  have h1 : ∀ k : A →₀ ℕ, crossSign k a 0 = 1 := fun k => by
    unfold crossSign
    rw [zero_mul, pow_zero]
  rw [sum_support_split g a _ (fun h => Finset.sum_eq_zero fun j _ => dif_neg (by omega)),
    ← crossSign_plugOther a n g hp τ x, crossGen_eq a (n + 1) g hp, h1, one_smul, one_smul]
  cases p with
  | zero =>
      rw [Finset.sum_eq_zero (fun j _ => dif_neg (by omega))]
      refine Eq.trans ?_ (zero_add _).symm
      exact horizDiff_plug_zero a n g hp (ezChain 0 0 τ) x
  | succ p' =>
      have hL := horizDiff_plug_succ a n g hp (L := p') (ezChain (p' + 1) 0 τ) x
      erw [hL]
      refine congrArg (· + _) ?_
      have hbd : HA.SmallChains.bd ℤ p' (ezChain (p' + 1) 0 τ) =
          HA.shuffleChain ℤ p' 0 (HA.SmallChains.bd ℤ p' (iotaChain (p' + 1))) τ :=
        ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.shuffleChain_bd_zero_right ℤ p'
          (iotaChain (p' + 1)) τ
      have ha : 0 < g.k a := by omega
      erw [hbd, shuffle_bd_iota]
      rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
      symm
      refine Fintype.sum_equiv (finCongr (by omega : g.k a + 1 = p' + 2)) _ _ fun j => ?_
      have hp'' : (hface g a ha j).k a = p' := by
        show augDec g.k a a = p'
        rw [augDec_same]
        omega
      rw [dif_pos ha, crossGen_eq a n (hface g a ha j) hp'', h1, one_smul]
      rw [← plug_push_coface a n g hp (finCongr (by omega : g.k a + 1 = p' + 2) j) ha j rfl hp''
          (ezChain p' 0 τ) x,
        push_coface_ezChain p' 0 (finCongr (by omega : g.k a + 1 = p' + 2) j) τ,
        map_smul, LinearMap.smul_apply]
      simp only [smul_smul]
      refine congrArg₂ (fun (c : ℤ) (v : augmentedChain Y A (X × E) n) => c • v) ?_ rfl
      show hsign Y g.i g.k a j.val =
        (-1) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a) * (-1) ^ (j.val)
      rw [hsign_eq, ← pow_add]

/-! ### The vertical differential -/

theorem augmentedDiff_plug (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N : ℕ} (hp : g.k a = p)
    (ρ : HA.singularChain ℤ (Pt p × E) N) (x : AugmentedOr Y A X g)
    [Fintype (Y.toFaceIndex.face g.i)] :
    augmentedDiff Y A (X × E) n (plug a (n + 1) g hp ρ x) =
      ∑ s : Y.toFaceIndex.face g.i, if Codim1 Y g.i s then
        plug a n (vface g s) hp ρ (faceOr Y.toFaceIndex g.i s x) else 0 := by
  have key := chain_hom_ext
    ((augmentedDiff Y A (X × E) n).comp ((plug a (n + 1) g hp (N := N)).flip x))
    (∑ s : Y.toFaceIndex.face g.i, if Codim1 Y g.i s then
      (plug a n (vface g s) hp).flip (faceOr Y.toFaceIndex g.i s x) else 0) (fun ρ₀ => ?_)
  · have h := LinearMap.congr_fun key ρ
    rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.sum_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> rfl
  letI : Fintype (Y.toFaceIndex.face (plugGen a g hp ρ₀).i) :=
    ‹Fintype (Y.toFaceIndex.face g.i)›
  rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.sum_apply, plug_single,
    augmentedDiff_augGen]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : Codim1 Y g.i s
  · erw [if_pos hs, if_pos hs]
    erw [LinearMap.flip_apply, plug_single]
    rfl
  · erw [if_neg hs, if_neg hs]
    rfl

theorem augmentedDiff_crossGen (a : A) (n : ℕ) (g : AugmentedGen Y A X) {m : ℕ}
    (τ : HA.singularChain ℤ E m) (x : AugmentedOr Y A X g)
    [Fintype (Y.toFaceIndex.face g.i)] :
    augmentedDiff Y A (X × E) n (crossGen a (n + 1) g τ x) =
      ∑ s : Y.toFaceIndex.face g.i, if Codim1 Y g.i s then
        crossGen a n (vface g s) τ (faceOr Y.toFaceIndex g.i s x) else 0 := by
  rw [crossGen_eq a (n + 1) g rfl, LinearMap.smul_apply, map_smul]
  erw [augmentedDiff_plug]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · exact smul_zero _

/-! ### The product of chains -/

/-- **The product at the index `a`** of augmented chains of degree `n` with singular chains of `E`
of degree `m`, with values in degree `N` (zero unless `N = n + m`). -/
def augmentedCross (a : A) (n N : ℕ) {m : ℕ} :
    HA.singularChain ℤ E m →ₗ[ℤ]
      (augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y A (X × E) N) where
  toFun τ := DirectSum.toModule ℤ (AugmentedGenN Y A X n) (augmentedChain Y A (X × E) N)
    fun g => crossGen a N g.1 τ
  map_add' τ τ' := by
    refine DirectSum.linearMap_ext ℤ fun g => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof, map_add]
  map_smul' c τ := by
    refine DirectSum.linearMap_ext ℤ fun g => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof, map_smul,
      RingHom.id_apply]

theorem augmentedCross_augGen (a : A) (n N : ℕ) {m : ℕ} (τ : HA.singularChain ℤ E m)
    (g : AugmentedGen Y A X) (h : AugmentedGen.degree Y A g = n) (x : AugmentedOr Y A X g) :
    augmentedCross a n N τ (augGen n g x) = crossGen a N g τ x := by
  rw [augGen_of_degree h]
  exact DirectSum.toModule_lof ℤ _ _

/-- Compatibility with the vertical differential (no hypothesis on orientations). -/
theorem augmentedDiff_cross (a : A) (n M : ℕ) {m : ℕ} (τ : HA.singularChain ℤ E m)
    (c : augmentedChain Y A X (n + 1)) :
    augmentedDiff Y A (X × E) M (augmentedCross a (n + 1) (M + 1) τ c) =
      augmentedCross a n M τ (augmentedDiff Y A X n c) := by
  have key : (augmentedDiff Y A (X × E) M).comp (augmentedCross a (n + 1) (M + 1) τ) =
      (augmentedCross a n M τ).comp (augmentedDiff Y A X n) := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, augmentedCross_augGen a _ _ _ g hg,
      augmentedDiff_crossGen, augmentedDiff_augGen, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rw [augmentedCross_augGen]
      have := degree_vface g s hs
      omega
    · rw [map_zero]
  exact LinearMap.congr_fun key c

theorem augmentedDiff_cross_zero (a : A) (M : ℕ) {m : ℕ} (τ : HA.singularChain ℤ E m)
    (c : augmentedChain Y A X 0) :
    augmentedDiff Y A (X × E) M (augmentedCross a 0 (M + 1) τ c) = 0 := by
  have key : (augmentedDiff Y A (X × E) M).comp (augmentedCross a 0 (M + 1) τ) = 0 := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
    rw [LinearMap.comp_apply, augmentedCross_augGen a _ _ _ g hg, augmentedDiff_crossGen]
    refine Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_
    unfold Codim1 at hs
    unfold AugmentedGen.degree augmentedDegree at hg
    omega
  exact LinearMap.congr_fun key c

/-- **Leibniz rule for the horizontal differential.** -/
theorem augmentedHorizDiff_cross (a : A) (n M : ℕ) {m : ℕ}
    (τ : HA.singularChain ℤ E (m + 1)) (c : augmentedChain Y A X (n + 1)) :
    augmentedHorizDiff Y A (X × E) M (augmentedCross a (n + 1) (M + 1) τ c) =
      augmentedCross a n M τ (augmentedHorizDiff Y A X n c) +
        (-1 : ℤ) ^ (n + 1) • augmentedCross a (n + 1) M (HA.SmallChains.bd ℤ m τ) c := by
  have key : (augmentedHorizDiff Y A (X × E) M).comp (augmentedCross a (n + 1) (M + 1) τ) =
      (augmentedCross a n M τ).comp (augmentedHorizDiff Y A X n) +
        (-1 : ℤ) ^ (n + 1) • augmentedCross a (n + 1) M (HA.SmallChains.bd ℤ m τ) := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      augmentedCross_augGen a _ _ _ g hg, augmentedCross_augGen a _ _ _ g hg,
      horizDiff_crossGen_succ, augmentedHorizDiff_augGen, hg, map_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hb
    · rw [map_smul, augmentedCross_augGen]
      have := degree_hface g b hb j
      omega
    · rw [map_zero]
  exact LinearMap.congr_fun key c

theorem augmentedHorizDiff_cross_of_degree_zero (a : A) (n M : ℕ)
    (τ : HA.singularChain ℤ E 0) (c : augmentedChain Y A X (n + 1)) :
    augmentedHorizDiff Y A (X × E) M (augmentedCross a (n + 1) (M + 1) τ c) =
      augmentedCross a n M τ (augmentedHorizDiff Y A X n c) := by
  have key : (augmentedHorizDiff Y A (X × E) M).comp (augmentedCross a (n + 1) (M + 1) τ) =
      (augmentedCross a n M τ).comp (augmentedHorizDiff Y A X n) := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, augmentedCross_augGen a _ _ _ g hg,
      horizDiff_crossGen_zero, augmentedHorizDiff_augGen, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hb
    · rw [map_smul, augmentedCross_augGen]
      have := degree_hface g b hb j
      omega
    · rw [map_zero]
  exact LinearMap.congr_fun key c

private theorem support_of_degree_zero {g : AugmentedGen Y A X}
    (hg : AugmentedGen.degree Y A g = 0) : g.k.support = ∅ := by
  refine Finset.eq_empty_of_forall_not_mem fun b hb => ?_
  have h1 : g.k b ≤ g.k.sum (fun _ n => n) :=
    Finset.single_le_sum (f := fun c => g.k c) (fun _ _ => Nat.zero_le _) hb
  have h2 := Finsupp.mem_support_iff.1 hb
  unfold AugmentedGen.degree augmentedDegree at hg
  omega

theorem augmentedHorizDiff_cross_zero (a : A) (M : ℕ) {m : ℕ}
    (τ : HA.singularChain ℤ E (m + 1)) (c : augmentedChain Y A X 0) :
    augmentedHorizDiff Y A (X × E) M (augmentedCross a 0 (M + 1) τ c) =
      augmentedCross a 0 M (HA.SmallChains.bd ℤ m τ) c := by
  have key : (augmentedHorizDiff Y A (X × E) M).comp (augmentedCross a 0 (M + 1) τ) =
      augmentedCross a 0 M (HA.SmallChains.bd ℤ m τ) := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    rw [LinearMap.comp_apply, augmentedCross_augGen a _ _ _ g hg,
      augmentedCross_augGen a _ _ _ g hg, horizDiff_crossGen_succ, support_of_degree_zero hg,
      Finset.sum_empty, zero_add, hg, pow_zero, one_smul]
  exact LinearMap.congr_fun key c

theorem augmentedHorizDiff_cross_zero_zero (a : A) (M : ℕ) (τ : HA.singularChain ℤ E 0)
    (c : augmentedChain Y A X 0) :
    augmentedHorizDiff Y A (X × E) M (augmentedCross a 0 (M + 1) τ c) = 0 := by
  have key : (augmentedHorizDiff Y A (X × E) M).comp (augmentedCross a 0 (M + 1) τ) = 0 := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    rw [LinearMap.comp_apply, augmentedCross_augGen a _ _ _ g hg, horizDiff_crossGen_zero,
      support_of_degree_zero hg, Finset.sum_empty]
    rfl
  exact LinearMap.congr_fun key c

end Horizontal

end ImplicitAtlas.Full.EQ.MFChainOps

end
