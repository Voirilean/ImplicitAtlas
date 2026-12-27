import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Product.Basic

/-!
# The orientation induced on a codimension-one face exists and is unique

A ball chart `c'` of the face is compared with ball charts `c` of the ambient manifold through
germs: an open piece of the open cube of `c'` on which the face inclusion, read in the two
charts, is affine and lands in one facet of the cube.  All germs give the same sign:

* two charts of the ambient manifold are compared on a half ball at a general boundary point,
  where the transition is affine, so that coherence of the orientation applies;
* for one chart, the sign is the sign of a cone determinant of an injective PL map into the
  boundary of the cube, hence locally constant.
-/

noncomputable section

open Set Filter Topology Metric

namespace ImplicitAtlas.Full.EQ.MFWellPosed.Face

open ImplicitAtlas.Full.EQ.MFWellPosed.Product
open Classical

/-! ### Finite closed covers -/

/-- A finite closed cover of a nonempty open set has a member with nonempty interior in it. -/
theorem exists_open_sub_of_cover {X ι : Type*} [TopologicalSpace X] (T : Finset ι) (F : ι → Set X)
    (hF : ∀ i ∈ T, IsClosed (F i)) {W : Set X} (hW : IsOpen W) (hne : W.Nonempty)
    (hcov : W ⊆ ⋃ i ∈ T, F i) :
    ∃ i ∈ T, ∃ W' : Set X, IsOpen W' ∧ W'.Nonempty ∧ W' ⊆ W ∧ W' ⊆ F i := by
  classical
  induction T using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    simpa using hcov hx
  | @insert a T _ ih =>
    by_cases h : W ⊆ F a
    · exact ⟨a, Finset.mem_insert_self _ _, W, hW, hne, Subset.rfl, h⟩
    · have hW' : IsOpen (W \ F a) := hW.sdiff (hF a (Finset.mem_insert_self _ _))
      have hne' : (W \ F a).Nonempty := Set.nonempty_diff.2 h
      obtain ⟨i, hi, V, h1, h2, h3, h4⟩ := ih
        (fun i hi => hF i (Finset.mem_insert_of_mem hi)) hW' hne' (fun x hx => by
          have := hcov hx.1
          rw [Finset.set_biUnion_insert] at this
          exact this.resolve_left hx.2)
      exact ⟨i, Finset.mem_insert_of_mem hi, V, h1, h2, h3.trans diff_subset, h4⟩

/-- An affine map carrying an open set into the boundary of the cube carries an open piece of it
into one facet. -/
theorem exists_facet {n m : ℕ} {W : Set (Euc n)} (hW : IsOpen W) (hne : W.Nonempty)
    (L : Euc n →ᵃ[ℝ] Euc m) (h : ∀ y ∈ W, L y ∈ cube m ∧ L y ∉ openCube m) :
    ∃ W' : Set (Euc n), IsOpen W' ∧ W'.Nonempty ∧ W' ⊆ W ∧
      ∃ (j : Fin m) (b : Bool), ∀ y ∈ W', L y j = if b then 1 else 0 := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hcl : ∀ p ∈ (Finset.univ : Finset (Fin m × Bool)),
      IsClosed {y : Euc n | L y p.1 = if p.2 then 1 else 0} := fun p _ =>
    isClosed_eq ((continuous_apply p.1).comp hLc) continuous_const
  obtain ⟨p, -, W', h1, h2, h3, h4⟩ := exists_open_sub_of_cover _ _ hcl hW hne (fun y hy => by
    obtain ⟨h5, h6⟩ := h y hy
    simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and, mem_setOf_eq]
    by_contra hc
    push_neg at hc
    apply h6
    intro i _
    have h0 := hc (i, false)
    have h1 := hc (i, true)
    simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
    exact ⟨lt_of_le_of_ne (h5.1 i) (Ne.symm h0), lt_of_le_of_ne (h5.2 i) h1⟩)
  exact ⟨W', h1, h2, h3, p.1, p.2, fun y hy => h4 hy⟩

/-! ### Signs and determinants -/

theorem signOf_neg_one_pow (n : ℕ) : signOf ((-1 : ℝ) ^ n) = (-1) ^ n := by
  have h1 : signOf (1 : ℝ) = 1 := by
    unfold signOf
    rw [if_pos one_pos]
  have h2 : signOf (-1 : ℝ) = -1 := by
    unfold signOf
    rw [if_neg (by norm_num)]
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ, signOf_mul (pow_ne_zero _ (by norm_num)) (by norm_num), ih, h2]

theorem facetSign_eq {k : ℕ} (j : Fin k) (b : Bool) :
    facetSign j b = signOf ((-1 : ℝ) ^ (j : ℕ) * (if b then 1 else -1)) := by
  cases b
  · simp only [facetSign, Bool.false_eq_true, if_false]
    rw [← pow_succ, signOf_neg_one_pow]
  · simp only [facetSign, if_true]
    rw [mul_one, signOf_neg_one_pow]

theorem facet_coeff_ne {k : ℕ} (j : Fin k) (b : Bool) :
    (-1 : ℝ) ^ (j : ℕ) * (if b then 1 else -1) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by split <;> norm_num)

theorem signOf_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) : signOf a = signOf b := by
  unfold signOf
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [if_pos ha, if_pos hb]
  · rw [if_neg ha.not_lt, if_neg hb.not_lt]

/-- Dropping the `j`-th coordinate. -/
def dropL {n : ℕ} (j : Fin (n + 1)) : Euc (n + 1) →ₗ[ℝ] Euc n := LinearMap.funLeft ℝ ℝ j.succAbove

/-- Inserting a zero `j`-th coordinate. -/
def insL {n : ℕ} (j : Fin (n + 1)) : Euc n →ₗ[ℝ] Euc (n + 1) where
  toFun v := Fin.insertNth j 0 v
  map_add' u v := by
    funext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp
  map_smul' r v := by
    funext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i <;> simp

theorem dropL_apply {n : ℕ} (j : Fin (n + 1)) (v : Euc (n + 1)) (k : Fin n) :
    dropL j v k = v (j.succAbove k) := rfl

theorem insL_same {n : ℕ} (j : Fin (n + 1)) (v : Euc n) : insL j v j = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) j 0 v

theorem insL_succAbove {n : ℕ} (j : Fin (n + 1)) (v : Euc n) (k : Fin n) :
    insL j v (j.succAbove k) = v k :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j 0 v k

theorem dropL_insL {n : ℕ} (j : Fin (n + 1)) (v : Euc n) : dropL j (insL j v) = v := by
  funext k
  rw [dropL_apply, insL_succAbove]

theorem insL_dropL {n : ℕ} (j : Fin (n + 1)) {v : Euc (n + 1)} (h : v j = 0) :
    insL j (dropL j v) = v := by
  funext i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · rw [insL_same, h]
  · rw [insL_succAbove, dropL_apply]

theorem castVec_dropCoord {k l m : ℕ} (h : k = l + 1) (hl : l = m) (hk : k = m + 1) (j : Fin k)
    (v : Euc k) : castVec hl (dropCoord h j v) = dropL (Fin.cast hk j) (castVec hk v) := by
  subst hl
  subst h
  rfl

theorem toMatrix'_entry {m n : ℕ} (f : Euc n →ₗ[ℝ] Euc m) (i : Fin m) (k : Fin n) :
    LinearMap.toMatrix' f i k = f (Pi.single k 1) i := by
  have e : (fun x => if x = k then (1 : ℝ) else 0) = Pi.single k 1 := by
    funext x
    simp [Pi.single_apply]
  rw [LinearMap.toMatrix'_apply, e]

/-- The determinant of the cone matrix over a map into a facet direction. -/
theorem det_cone_facet {n : ℕ} (j : Fin (n + 1)) (q : Euc (n + 1))
    (A : Euc n →ₗ[ℝ] Euc (n + 1)) (hA : ∀ v, A v j = 0) :
    LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight q +
        A.comp (LinearMap.funLeft ℝ ℝ Fin.succ)) =
      (-1) ^ (j : ℕ) * q j * LinearMap.det (dropL j ∘ₗ A) := by
  set F : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight q +
      A.comp (LinearMap.funLeft ℝ ℝ Fin.succ) with hF
  have hFv : ∀ v, F v = v 0 • q + A (fun x => v x.succ) := fun v => rfl
  have h0 : ∀ i, LinearMap.toMatrix' F i 0 = q i := by
    intro i
    have e : (fun x : Fin n => (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Euc (n + 1)) x.succ) = 0 := by
      funext x
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero x) 1
    rw [toMatrix'_entry, hFv, e, map_zero, add_zero, Pi.single_eq_same, one_smul]
  have hs : ∀ i (k : Fin n), LinearMap.toMatrix' F i k.succ = A (Pi.single k 1) i := by
    intro i k
    have e : (fun x : Fin n => (Pi.single k.succ (1 : ℝ) : Euc (n + 1)) x.succ) =
        Pi.single k 1 := by
      funext x
      simp [Pi.single_apply, Fin.succ_inj]
    rw [toMatrix'_entry, hFv, e, Pi.single_eq_of_ne (Fin.succ_ne_zero k).symm, zero_smul,
      zero_add]
  rw [← LinearMap.det_toMatrix' F, ← LinearMap.det_toMatrix' (dropL j ∘ₗ A),
    Matrix.det_succ_row (LinearMap.toMatrix' F) j, Finset.sum_eq_single 0]
  · rw [h0, Fin.val_zero, add_zero]
    refine congrArg _ (congrArg Matrix.det ?_)
    ext i k
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, hs, toMatrix'_entry]
    rfl
  · intro k _ hk
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 hk
    rw [hs, hA, mul_zero, zero_mul]
  · simp

/-- Transfer of the facet sign through a linear isomorphism of half spaces. -/
theorem cone_transfer {n : ℕ} (D : Euc (n + 1) →ₗ[ℝ] Euc (n + 1)) (j₁ j₂ : Fin (n + 1))
    (b₁ b₂ : Bool) (A : Euc n →ₗ[ℝ] Euc (n + 1)) (hA : ∀ v, A v j₁ = 0)
    (hD : ∀ v, v j₁ = 0 → D v j₂ = 0)
    (hsign : 0 < D (Pi.single j₁ 1) j₂ * (if b₁ then 1 else -1) * (if b₂ then 1 else -1))
    (hD0 : LinearMap.det D ≠ 0) (hA0 : LinearMap.det (dropL j₁ ∘ₗ A) ≠ 0) :
    facetSign j₂ b₂ * signOf (LinearMap.det (dropL j₂ ∘ₗ D ∘ₗ A)) =
      signOf (LinearMap.det D) *
        (facetSign j₁ b₁ * signOf (LinearMap.det (dropL j₁ ∘ₗ A))) := by
  set α := D (Pi.single j₁ 1) j₂ with hα
  set R := dropL j₂ ∘ₗ D ∘ₗ insL j₁ with hR
  have hDA : dropL j₂ ∘ₗ D ∘ₗ A = R ∘ₗ (dropL j₁ ∘ₗ A) := by
    refine LinearMap.ext fun v => ?_
    change dropL j₂ (D (A v)) = dropL j₂ (D (insL j₁ (dropL j₁ (A v))))
    rw [insL_dropL j₁ (hA v)]
  have hdet : LinearMap.det D = (-1) ^ ((j₂ : ℕ) + j₁) * α * LinearMap.det R := by
    rw [← LinearMap.det_toMatrix' D, ← LinearMap.det_toMatrix' R,
      Matrix.det_succ_row (LinearMap.toMatrix' D) j₂, Finset.sum_eq_single j₁]
    · rw [toMatrix'_entry]
      refine congrArg _ (congrArg Matrix.det ?_)
      ext i k
      rw [Matrix.submatrix_apply, toMatrix'_entry, toMatrix'_entry]
      have e : (Pi.single (j₁.succAbove k) 1 : Euc (n + 1)) = insL j₁ (Pi.single k 1) := by
        funext x
        refine Fin.succAboveCases j₁ ?_ (fun l => ?_) x
        · rw [insL_same, Pi.single_eq_of_ne (Fin.succAbove_ne j₁ k).symm]
        · rw [insL_succAbove, Pi.single_apply, Pi.single_apply]
          simp [Fin.succAbove_right_inj]
      rw [e]
      rfl
    · intro k _ hk
      have : LinearMap.toMatrix' D j₂ k = 0 := by
        rw [toMatrix'_entry]
        exact hD _ (Pi.single_eq_of_ne hk.symm 1)
      rw [this, mul_zero, zero_mul]
    · simp
  have hR0 : LinearMap.det R ≠ 0 := by
    intro h
    exact hD0 (by rw [hdet, h, mul_zero])
  rw [hDA, LinearMap.det_comp, facetSign_eq, facetSign_eq,
    ← signOf_mul (facet_coeff_ne _ _) (mul_ne_zero hR0 hA0),
    ← signOf_mul (facet_coeff_ne _ _) hA0,
    ← signOf_mul hD0 (mul_ne_zero (facet_coeff_ne _ _) hA0)]
  apply signOf_eq_of_mul_pos
  rw [hdet, pow_add]
  have hx : ∀ a : ℕ, (-1 : ℝ) ^ a * (-1) ^ a = 1 := fun a => by
    rw [← mul_pow]
    norm_num
  generalize (if b₁ then (1 : ℝ) else -1) = s₁ at hsign ⊢
  generalize (if b₂ then (1 : ℝ) else -1) = s₂ at hsign ⊢
  have e : ((-1 : ℝ) ^ (j₂ : ℕ) * s₂ * (LinearMap.det R * LinearMap.det (dropL j₁ ∘ₗ A))) *
      ((-1) ^ (j₂ : ℕ) * (-1) ^ (j₁ : ℕ) * α * LinearMap.det R *
        ((-1) ^ (j₁ : ℕ) * s₁ * LinearMap.det (dropL j₁ ∘ₗ A))) =
      (((-1 : ℝ) ^ (j₂ : ℕ) * (-1) ^ (j₂ : ℕ)) * ((-1) ^ (j₁ : ℕ) * (-1) ^ (j₁ : ℕ))) *
        (α * s₁ * s₂) * (LinearMap.det R * LinearMap.det (dropL j₁ ∘ₗ A)) ^ 2 := by
    ring
  rw [e, hx, hx, one_mul, one_mul]
  exact mul_pos hsign (sq_pos_of_ne_zero (mul_ne_zero hR0 hA0))

/-! ### Charts in cube coordinates -/

section Coords

variable {N m : ℕ} {A : Set (Euc N)}

/-- A ball chart with values in `ℝ^m`. -/
def cc (c : BallChart A) (h : c.k = m) (x : Euc N) : Euc m := castVec h (c.map x)

/-- The inverse of a ball chart, defined on `ℝ^m`. -/
def ci (c : BallChart A) (h : c.k = m) (u : Euc m) : Euc N := cinv c (castVec h.symm u)

theorem cc_mem_cube (c : BallChart A) (h : c.k = m) {x : Euc N} (hx : x ∈ c.dom) :
    cc c h x ∈ cube m := by
  subst h
  exact cmap_mem_cube c hx

theorem ci_mem_dom (c : BallChart A) (h : c.k = m) {u : Euc m} (hu : u ∈ cube m) :
    ci c h u ∈ c.dom := by
  subst h
  exact cinv_mem_dom c hu

theorem cc_ci (c : BallChart A) (h : c.k = m) {u : Euc m} (hu : u ∈ cube m) :
    cc c h (ci c h u) = u := by
  subst h
  exact cmap_cinv c hu

theorem ci_cc (c : BallChart A) (h : c.k = m) {x : Euc N} (hx : x ∈ c.dom) :
    ci c h (cc c h x) = x := by
  subst h
  exact cinv_cmap c hx

theorem pl_cc (c : BallChart A) (h : c.k = m) :
    IsPLMap (Subtype.val : c.dom → Euc N) (fun x => cc c h x.1) := by
  subst h
  exact pl_cmap c

theorem pl_ci (c : BallChart A) (h : c.k = m) :
    IsPLMap (Subtype.val : cube m → Euc m) (fun u => ci c h u.1) := by
  subst h
  exact pl_cinv c

theorem continuousOn_cc (c : BallChart A) (h : c.k = m) : ContinuousOn (cc c h) c.dom := by
  subst h
  exact continuousOn_cmap c

theorem continuousOn_ci (c : BallChart A) (h : c.k = m) : ContinuousOn (ci c h) (cube m) := by
  subst h
  exact continuousOn_cinv c

theorem exists_open_ci (c : BallChart A) (h : c.k = m) {x : Euc N} (hx : x ∈ c.dom)
    {Ω : Set (Euc N)} (hΩ : IsOpen Ω) (hxΩ : x ∈ Ω) :
    ∃ W : Set (Euc m), IsOpen W ∧ W.Nonempty ∧ W ⊆ openCube m ∧ ∀ y ∈ W, ci c h y ∈ Ω := by
  subst h
  exact exists_open_cinv c hx hΩ hxΩ

theorem interior_of_chart (c : BallChart A) (h : c.k = m) {x : Euc N} (hnhd : c.dom ∈ 𝓝[A] x)
    (hx : x ∈ c.dom) (ho : cc c h x ∈ openCube m) : IsPLInteriorPoint m A x := by
  subst h
  refine ⟨c.dom, c.dom_subset, hnhd, c.dom_ball, hx, c.toCube, fun i => ?_⟩
  have e : cc c rfl x = (c.toCube.toEquiv ⟨x, hx⟩).1 := cmap_of_mem c hx
  rw [e] at ho
  exact ho i (mem_univ i)

end Coords

/-! ### The face of a PL manifold with cells -/

/-- The data of a codimension-one face. -/
structure Setup where
  M : PLCellsData
  M' : PLCellsData
  incl : M'.space → M.space
  hM : M.IsPLCells
  hM' : M'.IsPLCells
  inj : Function.Injective incl
  pl : IsPLMap M'.emb (fun x => M.emb (incl x))
  bdry : ∀ x, ¬ IsPLInteriorPoint M.topDim M.carrier (M.emb (incl x))
  hdim : M'.topDim + 1 = M.topDim

namespace Setup

variable (S : Setup)

/-- The dimension of the face. -/
abbrev n : ℕ := S.M'.topDim

/-- The face inclusion in ambient coordinates. -/
def φ (z : Euc S.M'.amb) : Euc S.M.amb :=
  if h : z ∈ S.M'.carrier then S.M.emb (S.incl h.choose) else 0

theorem φ_emb (x : S.M'.space) : S.φ (S.M'.emb x) = S.M.emb (S.incl x) := by
  have h : S.M'.emb x ∈ S.M'.carrier := mem_range_self x
  rw [φ, dif_pos h, S.hM'.1 h.choose_spec]

theorem φ_mem {z : Euc S.M'.amb} (hz : z ∈ S.M'.carrier) : S.φ z ∈ S.M.carrier := by
  obtain ⟨x, rfl⟩ := hz
  rw [S.φ_emb]
  exact mem_range_self _

theorem φ_injOn : InjOn S.φ S.M'.carrier := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
  rw [S.φ_emb, S.φ_emb] at h
  rw [S.inj (S.hM.1 h)]

theorem pl_φ : IsPLMap (Subtype.val : S.M'.carrier → Euc S.M'.amb) (fun z => S.φ z.1) := by
  obtain ⟨T, hcov, hT⟩ := S.pl
  refine ⟨T, ?_, fun σ hσ => ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := z.2
    rw [← hx]
    exact hcov (mem_range_self x)
  · obtain ⟨L, hL⟩ := hT σ hσ
    refine ⟨L, fun z hz => ?_⟩
    obtain ⟨x, hx⟩ := z.2
    change S.φ z.1 = L z.1
    rw [← hx, S.φ_emb]
    exact hL x (by rw [hx]; exact hz)

theorem continuousOn_φ : ContinuousOn S.φ S.M'.carrier := by
  rw [continuousOn_iff_continuous_restrict]
  exact PL.IsPLMap.continuous_induced S.pl_φ

theorem kM (c : BallChart S.M.carrier) : c.k = S.n + 1 := by
  rw [chart_k S.hM c]
  exact S.hdim.symm

theorem kM' (c : BallChart S.M'.carrier) : c.k = S.n := chart_k S.hM' c

/-- The face inclusion read in two ball charts. -/
def face (c : BallChart S.M.carrier) (c' : BallChart S.M'.carrier) (y : Euc S.n) :
    Euc (S.n + 1) :=
  cc c (S.kM c) (S.φ (ci c' (S.kM' c') y))

theorem ci_mem_carrier (c' : BallChart S.M'.carrier) {y : Euc S.n} (hy : y ∈ cube S.n) :
    ci c' (S.kM' c') y ∈ S.M'.carrier :=
  c'.dom_subset (ci_mem_dom c' _ hy)

theorem pl_face (c : BallChart S.M.carrier) (c' : BallChart S.M'.carrier) {T : Set (Euc S.n)}
    (hT : T ⊆ cube S.n) (hdom : ∀ y ∈ T, S.φ (ci c' (S.kM' c') y) ∈ c.dom) :
    IsPLMap (Subtype.val : T → Euc S.n) (fun y => S.face c c' y.1) := by
  have h1 : IsPLMap (Subtype.val : T → Euc S.n) (fun y => ci c' (S.kM' c') y.1) :=
    pl_mono hT (pl_ci c' (S.kM' c'))
  have h2 : IsPLMap (Subtype.val : T → Euc S.n) (fun y => S.φ (ci c' (S.kM' c') y.1)) :=
    pl_comp (f := ci c' (S.kM' c')) (g := S.φ) h1 S.pl_φ
      (fun y hy => S.ci_mem_carrier c' (hT hy))
  exact pl_comp (f := fun y => S.φ (ci c' (S.kM' c') y)) (g := cc c (S.kM c)) h2
    (pl_cc c (S.kM c)) hdom

theorem face_injOn (c : BallChart S.M.carrier) (c' : BallChart S.M'.carrier) {T : Set (Euc S.n)}
    (hT : T ⊆ cube S.n) (hdom : ∀ y ∈ T, S.φ (ci c' (S.kM' c') y) ∈ c.dom) :
    InjOn (S.face c c') T := by
  intro y hy y' hy' h
  have h1 := congrArg (ci c (S.kM c)) h
  unfold face at h1
  rw [ci_cc c _ (hdom y hy), ci_cc c _ (hdom y' hy')] at h1
  have h2 := S.φ_injOn (S.ci_mem_carrier c' (hT hy)) (S.ci_mem_carrier c' (hT hy')) h1
  have h3 := congrArg (cc c' (S.kM' c')) h2
  rwa [cc_ci c' _ (hT hy), cc_ci c' _ (hT hy')] at h3

theorem face_not_open (c : BallChart S.M.carrier) (c' : BallChart S.M'.carrier) {y : Euc S.n}
    (hy : y ∈ cube S.n) (hnhd : c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' (S.kM' c') y))) :
    S.face c c' y ∉ openCube (S.n + 1) := by
  intro ho
  obtain ⟨x, hx⟩ := S.ci_mem_carrier c' hy
  unfold face at ho
  rw [← hx, S.φ_emb] at hnhd ho
  apply S.bdry x
  have hmem : S.M.emb (S.incl x) ∈ c.dom := mem_of_mem_nhdsWithin (mem_range_self _) hnhd
  have h := interior_of_chart c (S.kM c) hnhd hmem ho
  rwa [show S.n + 1 = S.M.topDim from S.hdim] at h

/-! ### Germs -/

/-- An open piece of the cube of a face chart on which the face inclusion is affine. -/
structure FGerm (c' : BallChart S.M'.carrier) where
  c : BallChart S.M.carrier
  j : Fin (S.n + 1)
  b : Bool
  W : Set (Euc S.n)
  isOpen : IsOpen W
  nonempty : W.Nonempty
  sub : W ⊆ openCube S.n
  L : Euc S.n →ᵃ[ℝ] Euc (S.n + 1)
  mem : ∀ y ∈ W, S.φ (ci c' (S.kM' c') y) ∈ c.dom
  eq : ∀ y ∈ W, S.face c c' y = L y
  facet : ∀ y ∈ W, L y j = if b then 1 else 0

namespace FGerm

variable {S} {c' : BallChart S.M'.carrier} (G : S.FGerm c')

/-- The sign determined by a germ. -/
def val (ε : Orientation S.M.carrier) : ℤˣ :=
  ε.sign G.c * facetSign G.j G.b * signOf (LinearMap.det (dropL G.j ∘ₗ G.L.linear))

theorem sub_cube : G.W ⊆ cube S.n := G.sub.trans (openCube_subset_cube _)

theorem L_mem {y : Euc S.n} (hy : y ∈ G.W) : G.L y ∈ cube (S.n + 1) := by
  rw [← G.eq y hy]
  exact cc_mem_cube _ _ (G.mem y hy)

theorem linear_injective : Function.Injective G.L.linear := by
  refine linear_injective_of_injOn G.isOpen G.nonempty fun y hy y' hy' h => ?_
  rw [← G.eq y hy, ← G.eq y' hy'] at h
  exact S.face_injOn G.c c' G.sub_cube G.mem hy hy' h

theorem facet_linear (v : Euc S.n) : G.L.linear v G.j = 0 := by
  obtain ⟨x, hx⟩ := G.nonempty
  have h := linear_eq_zero_of_open G.isOpen hx
    ((LinearMap.funLeft ℝ ℝ (fun _ : Fin 1 => G.j)).comp G.L.linear) (fun w hw => by
      funext i
      change G.L.linear (w - x) G.j = 0
      rw [← affine_sub, Pi.sub_apply, G.facet w hw, G.facet x hx, sub_self])
  exact congrFun (LinearMap.congr_fun h v) 0

theorem drop_det_ne : LinearMap.det (dropL G.j ∘ₗ G.L.linear) ≠ 0 := by
  have hinj : Function.Injective (dropL G.j ∘ₗ G.L.linear) := by
    intro u v huv
    apply G.linear_injective
    rw [← insL_dropL G.j (G.facet_linear u), ← insL_dropL G.j (G.facet_linear v)]
    exact congrArg (insL G.j) huv
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ hinj)).ne_zero

theorem range_linear : LinearMap.range G.L.linear =
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (S.n + 1) => ℝ) G.j) := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact G.facet_linear v
  · rw [LinearMap.finrank_range_of_inj G.linear_injective]
    have h := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (S.n + 1) => ℝ) G.j)
    have hs : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (S.n + 1) => ℝ) G.j) = ⊤ :=
      LinearMap.range_eq_top.2 (Function.surjective_eval G.j)
    rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    rw [Module.finrank_fin_fun]
    omega

theorem relint {y : Euc S.n} (hy : y ∈ G.W) {i : Fin (S.n + 1)} (hi : i ≠ G.j) :
    G.L y i ∈ Ioo (0 : ℝ) 1 := by
  have hr : (Pi.single i 1 : Euc (S.n + 1)) ∈ LinearMap.range G.L.linear := by
    rw [G.range_linear, LinearMap.mem_ker, LinearMap.proj_apply]
    exact Pi.single_eq_of_ne hi.symm 1
  obtain ⟨w, hw⟩ := hr
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 G.isOpen y hy
  set t : ℝ := r / (2 * (‖w‖ + 1)) with ht
  have htpos : 0 < t := div_pos hr (by positivity)
  have htw : ‖t • w‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg htpos.le]
    have h1 : t * (‖w‖ + 1) = r / 2 := by
      rw [ht]
      field_simp
      ring
    have h2 : t * ‖w‖ ≤ t * (‖w‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
    linarith
  have h1 : y + t • w ∈ G.W := hball (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
  have h2 : y + -(t • w) ∈ G.W := hball (by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_neg])
  have l1 : G.L (y + t • w) i = G.L y i + t := by
    rw [affine_add, map_smul, hw, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  have l2 : G.L (y + -(t • w)) i = G.L y i - t := by
    rw [affine_add, map_neg, map_smul, hw, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, sub_eq_add_neg]
  have e1 := (G.L_mem h1).2 i
  have e2 := (G.L_mem h2).1 i
  rw [l1] at e1
  rw [l2] at e2
  simp only [Pi.zero_apply, Pi.one_apply] at e1 e2
  exact ⟨by linarith, by linarith⟩

/-- A germ restricted to a smaller open set. -/
def restrict (W' : Set (Euc S.n)) (h1 : IsOpen W') (h2 : W'.Nonempty) (h3 : W' ⊆ G.W) :
    S.FGerm c' :=
  ⟨G.c, G.j, G.b, W', h1, h2, h3.trans G.sub, G.L, fun y hy => G.mem y (h3 hy),
    fun y hy => G.eq y (h3 hy), fun y hy => G.facet y (h3 hy)⟩

theorem restrict_val (W' : Set (Euc S.n)) (h1 : IsOpen W') (h2 : W'.Nonempty) (h3 : W' ⊆ G.W)
    (ε : Orientation S.M.carrier) : (G.restrict W' h1 h2 h3).val ε = G.val ε := rfl

end FGerm

/-! ### Change of the ambient chart -/

set_option maxHeartbeats 2000000 in
/-- A germ can be moved to any ambient chart which is a neighbourhood of its image. -/
theorem transfer (c' : BallChart S.M'.carrier) (G : S.FGerm c') (c₀ : BallChart S.M.carrier)
    (hc₀ : ∀ y ∈ G.W, c₀.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' (S.kM' c') y))) :
    ∃ G' : S.FGerm c', G'.c = c₀ ∧ G'.W ⊆ G.W ∧ ∀ ε, G'.val ε = G.val ε := by
  obtain ⟨y₀, hy₀⟩ := G.nonempty
  set c₁ := G.c with hc₁
  set q₀ := G.L y₀ with hq₀def
  have hq₀ : q₀ ∈ cube (S.n + 1) := G.L_mem hy₀
  have hX : ci c₁ (S.kM c₁) q₀ = S.φ (ci c' (S.kM' c') y₀) := by
    rw [hq₀def, ← G.eq y₀ hy₀]
    exact ci_cc c₁ _ (G.mem y₀ hy₀)
  obtain ⟨Ω, hΩ, hXΩ, hΩsub⟩ := mem_nhdsWithin.1 (hc₀ y₀ hy₀)
  have hpre : ci c₁ (S.kM c₁) ⁻¹' Ω ∈ 𝓝[cube (S.n + 1)] q₀ :=
    (continuousOn_ci c₁ _ q₀ hq₀).preimage_mem_nhdsWithin (hΩ.mem_nhds (by rw [hX]; exact hXΩ))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  -- a box around `q₀`, carried into the domain of `c₀`
  set B : Set (Euc (S.n + 1)) := cube (S.n + 1) ∩ closedBall q₀ (r / 2) with hBdef
  have hBΩ : ∀ u ∈ B, ci c₁ (S.kM c₁) u ∈ Ω ∩ S.M.carrier := fun u hu =>
    ⟨hball ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hu.2) (by linarith)), hu.1⟩,
      c₁.dom_subset (ci_mem_dom c₁ _ hu.1)⟩
  have hpl : IsPLMap (Subtype.val : B → Euc (S.n + 1))
      (fun u => cc c₀ (S.kM c₀) (ci c₁ (S.kM c₁) u.1)) :=
    pl_comp (f := ci c₁ (S.kM c₁)) (g := cc c₀ (S.kM c₀))
      (pl_mono inter_subset_left (pl_ci c₁ _)) (pl_cc c₀ _) (fun u hu => hΩsub (hBΩ u hu))
  obtain ⟨T, hcov, haff⟩ := hpl
  have hBconv : Convex ℝ B :=
    ((cube_eq_pi (S.n + 1)).symm ▸ convex_pi fun _ _ => convex_Icc (0 : ℝ) 1 :
      Convex ℝ (cube (S.n + 1))).inter (convex_closedBall _ _)
  have hBclosed : IsClosed B := (show IsClosed (cube (S.n + 1)) from isClosed_Icc).inter
    isClosed_ball
  have hBint : (interior B).Nonempty := by
    have h1 : q₀ ∈ closure (openCube (S.n + 1)) := by
      rw [closure_openCube]
      exact hq₀
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 (ball q₀ (r / 2)) isOpen_ball
      (mem_ball_self (by linarith))
    have h3 : openCube (S.n + 1) ∩ ball q₀ (r / 2) ⊆ B := fun w hw =>
      ⟨openCube_subset_cube _ hw.1, ball_subset_closedBall hw.2⟩
    exact ⟨z, interior_maximal h3 ((isOpen_openCube _).inter isOpen_ball) ⟨hz2, hz1⟩⟩
  set K : Finset (Euc (S.n + 1)) → Set (Euc (S.n + 1)) :=
    fun σ => convexHull ℝ (σ : Set (Euc (S.n + 1))) with hK
  have hhull : ∀ σ : Finset (Euc (S.n + 1)), IsClosed (K σ) :=
    fun σ => (σ.finite_toSet.isCompact_convexHull).isClosed
  set Tf := T.filter (fun σ => (interior (K σ ∩ B)).Nonempty)
    with hTf
  have hfull : B ⊆ ⋃ σ ∈ Tf, K σ := by
    have hFc : IsClosed (⋃ σ ∈ Tf, K σ) :=
      isClosed_biUnion_finset fun σ _ => hhull σ
    have hint : interior B ⊆ ⋃ σ ∈ Tf, K σ := by
      intro z hz
      by_contra hzF
      set V := interior B \ ⋃ σ ∈ Tf, K σ with hV
      have hVo : IsOpen V := isOpen_interior.sdiff hFc
      have hVc : V ⊆ ⋃ σ ∈ T.filter (fun σ =>
          ¬ (interior (K σ ∩ B)).Nonempty),
          K σ ∩ B := by
        intro w hw
        have hwB := interior_subset hw.1
        have := hcov ⟨⟨w, hwB⟩, rfl⟩
        simp only [mem_iUnion, exists_prop] at this
        obtain ⟨σ, hσ, hwσ⟩ := this
        simp only [mem_iUnion, exists_prop]
        refine ⟨σ, Finset.mem_filter.2 ⟨hσ, fun hne => hw.2 ?_⟩, hwσ, hwB⟩
        simp only [mem_iUnion, exists_prop]
        exact ⟨σ, Finset.mem_filter.2 ⟨hσ, hne⟩, hwσ⟩
      obtain ⟨σ, hσ, V', h1, h2, -, h4⟩ := exists_open_sub_of_cover _
        (fun σ : Finset (Euc (S.n + 1)) => K σ ∩ B)
        (fun σ _ => (hhull σ).inter hBclosed) hVo ⟨z, hz, hzF⟩ hVc
      exact (Finset.mem_filter.1 hσ).2 (h2.mono (interior_maximal h4 h1))
    calc B ⊆ closure B := subset_closure
      _ = closure (interior B) := (hBconv.closure_interior_eq_closure_of_nonempty_interior
          hBint).symm
      _ ⊆ _ := closure_minimal hint hFc
  -- a full-dimensional piece meeting the facet in an open set
  have hLc : Continuous G.L := G.L.continuous_of_finiteDimensional
  set W1 := G.W ∩ G.L ⁻¹' ball q₀ (r / 2) with hW1
  have hW1o : IsOpen W1 := G.isOpen.inter (isOpen_ball.preimage hLc)
  have hW1ne : W1.Nonempty := ⟨y₀, hy₀, mem_ball_self (by linarith)⟩
  obtain ⟨σ, hσ, W2, hW2o, hW2ne, hW2W, hW2σ⟩ := exists_open_sub_of_cover Tf
    (fun σ => G.L ⁻¹' K σ)
    (fun σ _ => (hhull σ).preimage hLc) hW1o hW1ne (fun y hy => by
      have : G.L y ∈ B := ⟨G.L_mem hy.1, ball_subset_closedBall hy.2⟩
      simpa only [mem_iUnion, mem_preimage] using hfull this)
  obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hσ).2
  have haC : a ∈ K σ := (interior_subset ha).1
  have haopen : a ∈ openCube (S.n + 1) := by
    rw [← interior_cube]
    exact interior_mono (inter_subset_right.trans inter_subset_left) ha
  obtain ⟨y₁, hy₁⟩ := hW2ne
  set q₁ := G.L y₁ with hq₁
  set β : ℝ := if G.b then 1 else 0 with hβ
  have hq₁j : q₁ G.j = β := G.facet y₁ (hW2W hy₁).1
  have haj := haopen G.j (mem_univ _)
  have haβ : a G.j - β ≠ 0 := by
    rw [hβ]
    cases G.b
    · simp only [Bool.false_eq_true, if_false, sub_zero]
      exact haj.1.ne'
    · simp only [if_true]
      exact sub_ne_zero.2 haj.2.ne
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective G.L.linear
    (LinearMap.ker_eq_bot.2 G.linear_injective)
  set τ : Euc (S.n + 1) → ℝ := fun u => (u G.j - β) / (a G.j - β) with hτ
  set w : Euc (S.n + 1) → Euc (S.n + 1) := fun u => (1 - τ u)⁻¹ • (u - τ u • a) with hw
  set yy : Euc (S.n + 1) → Euc S.n := fun u => y₁ + P (w u - q₁) with hyy
  have hτq : τ q₁ = 0 := by simp only [hτ, hq₁j, sub_self, zero_div]
  have hwq : w q₁ = q₁ := by simp only [hw, hτq, sub_zero, inv_one, one_smul, zero_smul]
  have hyq : yy q₁ = y₁ := by simp only [hyy, hwq, sub_self, map_zero, add_zero]
  have hτc : Continuous τ := ((continuous_apply G.j).sub continuous_const).div_const _
  have hev : ∀ᶠ u in 𝓝 q₁, τ u < 1 ∧ yy u ∈ W2 ∧ u ∈ ball q₀ (r / 2) := by
    have h1 : ∀ᶠ u in 𝓝 q₁, τ u < 1 :=
      hτc.continuousAt.eventually_lt_const (by rw [hτq]; exact one_pos)
    have h2 : ContinuousAt yy q₁ := by
      have hwc : ContinuousAt w q₁ := by
        refine ContinuousAt.smul ?_ (continuousAt_id.sub (hτc.continuousAt.smul continuousAt_const))
        exact (continuousAt_const.sub hτc.continuousAt).inv₀ (by rw [hτq, sub_zero]; exact one_ne_zero)
      exact continuousAt_const.add (P.continuous_of_finiteDimensional.continuousAt.comp
        (hwc.sub continuousAt_const))
    have h3 : ∀ᶠ u in 𝓝 q₁, yy u ∈ W2 := h2.preimage_mem_nhds (hW2o.mem_nhds (by rw [hyq]; exact hy₁))
    have h4 : ∀ᶠ u in 𝓝 q₁, u ∈ ball q₀ (r / 2) :=
      isOpen_ball.mem_nhds (show q₁ ∈ ball q₀ (r / 2) from (hW2W hy₁).2)
    exact h1.and (h3.and h4)
  obtain ⟨r1, hr1, hr1sub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨Lσ, hLσ⟩ := haff σ (Finset.mem_filter.1 hσ).1
  have hT : ∀ u ∈ cube (S.n + 1) ∩ ball q₁ r1,
      u ∈ B ∧ cc c₀ (S.kM c₀) (ci c₁ (S.kM c₁) u) = Lσ u := by
    rintro u ⟨hu, hub⟩
    obtain ⟨hτ1, hyW, hub0⟩ := hr1sub u hub
    have huB : u ∈ B := ⟨hu, ball_subset_closedBall hub0⟩
    have hτ0 : 0 ≤ τ u := by
      have h1 := hu.1 G.j
      have h2 := hu.2 G.j
      simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
      simp only [hτ, hβ]
      cases G.b
      · simp only [Bool.false_eq_true, if_false, sub_zero]
        exact div_nonneg h1 haj.1.le
      · simp only [if_true]
        exact div_nonneg_of_nonpos (by linarith) (by linarith [haj.2])
    have h1τ : (1 - τ u) ≠ 0 := by
      have : 0 < 1 - τ u := by linarith
      exact this.ne'
    have hwj : w u G.j = β := by
      have : τ u * (a G.j - β) = u G.j - β := by
        simp only [hτ]
        exact div_mul_cancel₀ _ haβ
      simp only [hw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [inv_mul_eq_iff_eq_mul₀ h1τ]
      linear_combination -this
    have hker : w u - q₁ ∈ LinearMap.range G.L.linear := by
      rw [G.range_linear, LinearMap.mem_ker, LinearMap.proj_apply, Pi.sub_apply, hwj, hq₁j,
        sub_self]
    have hLP : G.L.linear (P (w u - q₁)) = w u - q₁ := by
      obtain ⟨v, hv⟩ := hker
      rw [← hv]
      have := LinearMap.congr_fun hP v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this]
    have hLy : G.L (yy u) = w u := by
      simp only [hyy]
      rw [affine_add, hLP, ← hq₁, add_sub_cancel]
    have hwσ : w u ∈ K σ := by
      rw [← hLy]
      exact hW2σ hyW
    have huσ : u ∈ K σ := by
      have e : u = (1 - τ u) • w u + τ u • a := by
        simp only [hw]
        rw [smul_inv_smul₀ h1τ, sub_add_cancel]
      rw [e]
      exact (convex_convexHull ℝ (σ : Set (Euc (S.n + 1)))) hwσ haC (by linarith) hτ0 (by ring)
    exact ⟨huB, hLσ ⟨u, huB⟩ huσ⟩
  -- the transition is injective near the facet
  have hq₁c : q₁ ∈ cube (S.n + 1) := G.L_mem (hW2W hy₁).1
  have hTinj : Function.Injective Lσ.linear := by
    have hne : (openCube (S.n + 1) ∩ ball q₁ r1).Nonempty := by
      have h1 : q₁ ∈ closure (openCube (S.n + 1)) := by
        rw [closure_openCube]
        exact hq₁c
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 (ball q₁ r1) isOpen_ball (mem_ball_self hr1)
      exact ⟨z, hz2, hz1⟩
    refine linear_injective_of_injOn ((isOpen_openCube _).inter isOpen_ball) hne
      fun u hu u' hu' h => ?_
    have h1 := hT u ⟨openCube_subset_cube _ hu.1, hu.2⟩
    have h2 := hT u' ⟨openCube_subset_cube _ hu'.1, hu'.2⟩
    rw [← h1.2, ← h2.2] at h
    have h3 := congrArg (ci c₀ (S.kM c₀)) h
    rw [ci_cc c₀ _ (hΩsub (hBΩ u h1.1)), ci_cc c₀ _ (hΩsub (hBΩ u' h2.1))] at h3
    have h4 := congrArg (cc c₁ (S.kM c₁)) h3
    rwa [cc_ci c₁ _ h1.1.1, cc_ci c₁ _ h2.1.1] at h4
  -- the image of the facet lies in one facet of the second chart
  set W3 := W2 ∩ G.L ⁻¹' ball q₁ r1 with hW3
  have hW3o : IsOpen W3 := hW2o.inter (isOpen_ball.preimage hLc)
  have hW3ne : W3.Nonempty := ⟨y₁, hy₁, mem_ball_self hr1⟩
  have hW3G : W3 ⊆ G.W := fun y hy => (hW2W hy.1).1
  have hTL : ∀ y ∈ W3, Lσ (G.L y) = S.face c₀ c' y := by
    intro y hy
    have h1 := hT (G.L y) ⟨G.L_mem (hW3G hy), hy.2⟩
    have h2 : ci c₁ (S.kM c₁) (G.L y) = S.φ (ci c' (S.kM' c') y) := by
      rw [← G.eq y (hW3G hy)]
      exact ci_cc c₁ _ (G.mem y (hW3G hy))
    rw [← h1.2, h2]
    rfl
  have hmem₀ : ∀ y ∈ G.W, S.φ (ci c' (S.kM' c') y) ∈ c₀.dom := fun y hy =>
    mem_of_mem_nhdsWithin (S.φ_mem (S.ci_mem_carrier c' (G.sub_cube hy))) (hc₀ y hy)
  obtain ⟨W4, hW4o, hW4ne, hW43, j₂, b₂, hfac⟩ := exists_facet hW3o hW3ne (Lσ.comp G.L)
    (fun y hy => by
      change Lσ (G.L y) ∈ _ ∧ Lσ (G.L y) ∉ _
      rw [hTL y hy]
      exact ⟨cc_mem_cube _ _ (hmem₀ y (hW3G hy)),
        S.face_not_open c₀ c' (G.sub_cube (hW3G hy)) (hc₀ y (hW3G hy))⟩)
  have hW4G : W4 ⊆ G.W := hW43.trans hW3G
  let G' : S.FGerm c' := ⟨c₀, j₂, b₂, W4, hW4o, hW4ne, hW4G.trans G.sub, Lσ.comp G.L,
    fun y hy => hmem₀ y (hW4G hy), fun y hy => (hTL y (hW43 hy)).symm, hfac⟩
  refine ⟨G', rfl, hW4G, fun ε => ?_⟩
  -- a point of the facet where both charts see a neighbourhood
  obtain ⟨y₃, hy₃⟩ := hW4ne
  set q₃ := G.L y₃ with hq₃
  have hq₃b : q₃ ∈ ball q₁ r1 := (hW43 hy₃).2
  have hq₃c : q₃ ∈ cube (S.n + 1) := G.L_mem (hW4G hy₃)
  have hq₃j : q₃ G.j = β := G.facet y₃ (hW4G hy₃)
  have hq₃i : ∀ i, i ≠ G.j → q₃ i ∈ Ioo (0 : ℝ) 1 := fun i hi => G.relint (hW4G hy₃) hi
  obtain ⟨r3, hr3, hr3sub⟩ := Metric.isOpen_iff.1 isOpen_ball q₃ hq₃b
  have hTq : Lσ q₃ = cc c₀ (S.kM c₀) (ci c₁ (S.kM c₁) q₃) :=
    ((hT q₃ ⟨hq₃c, hq₃b⟩).2).symm
  set z := ci c₁ (S.kM c₁) q₃ with hz
  have hzφ : z = S.φ (ci c' (S.kM' c') y₃) := by
    rw [hz, hq₃, ← G.eq y₃ (hW4G hy₃)]
    exact ci_cc c₁ _ (G.mem y₃ (hW4G hy₃))
  have hznhd : c₀.dom ∈ 𝓝[S.M.carrier] z := by
    rw [hzφ]
    exact hc₀ y₃ (hW4G hy₃)
  set α := Lσ.linear (Pi.single G.j 1) j₂ with hα
  have hkerT : ∀ v : Euc (S.n + 1), v G.j = 0 → Lσ.linear v j₂ = 0 := by
    intro v hv
    have : v ∈ LinearMap.range G.L.linear := by
      rw [G.range_linear]
      exact hv
    obtain ⟨u, rfl⟩ := this
    exact G'.facet_linear u
  have hTv : ∀ v : Euc (S.n + 1), Lσ.linear v j₂ = α * v G.j := by
    intro v
    have h := hkerT (v - v G.j • (Pi.single G.j 1 : Euc (S.n + 1))) (by
      rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h
    rw [h, ← hα, mul_comm]
  have hTsurj : Function.Surjective Lσ.linear := LinearMap.injective_iff_surjective.1 hTinj
  have hα0 : α ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := hTsurj (Pi.single j₂ 1)
    have h1 := hTv v
    rw [hv, Pi.single_eq_same, h0, zero_mul] at h1
    exact one_ne_zero h1
  set s₁ : ℝ := if G.b then 1 else -1 with hs₁
  set s₂ : ℝ := if b₂ then 1 else -1 with hs₂
  have hβs : β = (1 + s₁) / 2 := by
    rw [hβ, hs₁]
    cases G.b <;> norm_num
  have hβ₂ : Lσ q₃ j₂ = (1 + s₂) / 2 := by
    have : (Lσ.comp G.L) y₃ j₂ = if b₂ then 1 else 0 := hfac y₃ hy₃
    change Lσ q₃ j₂ = _ at this
    rw [this, hs₂]
    cases b₂ <;> norm_num
  have hs₁2 : s₁ = 1 ∨ s₁ = -1 := by
    rw [hs₁]
    cases G.b <;> simp
  have hs₂2 : s₂ = 1 ∨ s₂ = -1 := by
    rw [hs₂]
    cases b₂ <;> simp
  have hsign : 0 < α * s₁ * s₂ := by
    set t : ℝ := min (r3 / 2) (1 / 2) with ht
    have htpos : 0 < t := lt_min (by linarith) (by norm_num)
    set u := q₃ + (-(s₁ * t)) • (Pi.single G.j 1 : Euc (S.n + 1)) with hu
    have hsn : ‖s₁‖ = 1 := by
      rcases hs₁2 with h | h <;> rw [h] <;> norm_num
    have hub : u ∈ ball q₃ r3 := by
      rw [mem_ball, dist_eq_norm, hu, add_sub_cancel_left, norm_smul, norm_neg, norm_mul, hsn,
        one_mul, Real.norm_of_nonneg htpos.le]
      have h1 : ‖(Pi.single G.j 1 : Euc (S.n + 1))‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        rw [Pi.single_apply]
        split <;> simp
      calc t * ‖(Pi.single G.j 1 : Euc (S.n + 1))‖ ≤ t * 1 := mul_le_mul_of_nonneg_left h1 htpos.le
        _ < r3 := by
          rw [mul_one]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have huj : u G.j = β - s₁ * t := by
      rw [hu, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hq₃j,
        sub_eq_add_neg]
    have hui : ∀ i, i ≠ G.j → u i = q₃ i := by
      intro i hi
      rw [hu, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, add_zero]
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    have huc : u ∈ cube (S.n + 1) := by
      have key : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
        intro i
        by_cases hi : i = G.j
        · rw [hi, huj, hβs]
          rcases hs₁2 with h | h <;> rw [h] <;> constructor <;> linarith
        · rw [hui i hi]
          exact ⟨(hq₃i i hi).1.le, (hq₃i i hi).2.le⟩
      exact ⟨fun i => (key i).1, fun i => (key i).2⟩
    have h1 := hT u ⟨huc, hr3sub hub⟩
    have hTu : Lσ u ∈ cube (S.n + 1) := by
      rw [← h1.2]
      exact cc_mem_cube _ _ (hΩsub (hBΩ u h1.1))
    have h2 := hTu.1 j₂
    have h3 := hTu.2 j₂
    have h4 : Lσ u j₂ = (1 + s₂) / 2 + α * (-(s₁ * t)) := by
      rw [hu, affine_add, Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul, ← hα, hβ₂,
        mul_comm α]
    rw [h4] at h2 h3
    simp only [Pi.zero_apply, Pi.one_apply] at h2 h3
    have h5 : 0 ≤ α * s₁ * s₂ := by
      rcases hs₂2 with h | h <;> rw [h] at h2 h3 ⊢
      · have : 0 ≤ α * s₁ * t := by nlinarith
        have := nonneg_of_mul_nonneg_left this htpos
        linarith
      · have : α * s₁ * t ≤ 0 := by nlinarith
        have : α * s₁ ≤ 0 := by
          by_contra hc
          exact absurd this (not_le.2 (mul_pos (not_le.1 hc) htpos))
        linarith
    refine lt_of_le_of_ne h5 (Ne.symm ?_)
    refine mul_ne_zero (mul_ne_zero hα0 ?_) ?_
    · rcases hs₁2 with h | h <;> rw [h] <;> norm_num
    · rcases hs₂2 with h | h <;> rw [h] <;> norm_num
  -- coherence of the ambient orientation
  set U : Set (Euc S.M.amb) := ci c₁ (S.kM c₁) '' (cube (S.n + 1) ∩ ball q₃ r3) with hU
  have hzU : z ∈ U := ⟨q₃, ⟨hq₃c, mem_ball_self hr3⟩, rfl⟩
  have hUsub : U ⊆ c₁.dom ∩ c₀.dom := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨ci_mem_dom c₁ _ hu.1, hΩsub (hBΩ u (hT u ⟨hu.1, hr3sub hu.2⟩).1)⟩
  have hUnhd : U ∈ 𝓝[S.M.carrier] z := by
    set E := LinearEquiv.ofInjectiveEndo Lσ.linear hTinj with hE
    have hEv : ∀ v, Lσ.linear (E.symm v) = v := fun v => E.apply_symm_apply v
    set uu : Euc (S.n + 1) → Euc (S.n + 1) := fun v => q₃ + E.symm (v - Lσ q₃) with huu
    have huq : uu (Lσ q₃) = q₃ := by simp only [huu, sub_self, map_zero, add_zero]
    have huc : Continuous uu := continuous_const.add
      ((E.symm.toLinearMap.continuous_of_finiteDimensional).comp
        (continuous_id.sub continuous_const))
    have hopen : IsOpen {u : Euc (S.n + 1) | (∀ i, i ≠ G.j → u i ∈ Ioo (0 : ℝ) 1) ∧
        u G.j ∈ Ioo (β - 1 / 2) (β + 1 / 2) ∧ u ∈ ball q₃ r3} := by
      refine IsOpen.and ?_ (IsOpen.and (isOpen_Ioo.preimage (continuous_apply G.j)) isOpen_ball)
      have e : {u : Euc (S.n + 1) | ∀ i, i ≠ G.j → u i ∈ Ioo (0 : ℝ) 1} =
          Set.pi {i | i ≠ G.j} fun _ => Ioo (0 : ℝ) 1 := rfl
      rw [e]
      exact isOpen_set_pi (Set.toFinite _) fun _ _ => isOpen_Ioo
    have hev : ∀ᶠ v in 𝓝 (Lσ q₃), uu v ∈ {u : Euc (S.n + 1) |
        (∀ i, i ≠ G.j → u i ∈ Ioo (0 : ℝ) 1) ∧
          u G.j ∈ Ioo (β - 1 / 2) (β + 1 / 2) ∧ u ∈ ball q₃ r3} := by
      refine huc.continuousAt.preimage_mem_nhds (hopen.mem_nhds ?_)
      rw [huq]
      refine ⟨hq₃i, ?_, mem_ball_self hr3⟩
      rw [hq₃j]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨r4, hr4, hr4sub⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have h1 : cc c₀ (S.kM c₀) ⁻¹' ball (Lσ q₃) r4 ∈ 𝓝[c₀.dom] z := by
      refine (continuousOn_cc c₀ _ z (hUsub hzU).2).preimage_mem_nhdsWithin
        (isOpen_ball.mem_nhds ?_)
      rw [← hTq]
      exact mem_ball_self hr4
    filter_upwards [nhdsWithin_le_of_mem hznhd h1, hznhd] with x hx1 hx2
    set v := cc c₀ (S.kM c₀) x with hv
    have hvc : v ∈ cube (S.n + 1) := cc_mem_cube _ _ hx2
    obtain ⟨hui, huj, hub⟩ := hr4sub v hx1
    set u := uu v with hu
    have hTu : Lσ u = v := by
      rw [hu]
      simp only [huu]
      rw [affine_add, hEv, add_sub_cancel]
    have huj' : u G.j = β + (v j₂ - (1 + s₂) / 2) / α := by
      have h := hTv (u - q₃)
      rw [← affine_sub, Pi.sub_apply, hTu, hβ₂, Pi.sub_apply, hq₃j] at h
      rw [h]
      field_simp
    have hucube : u ∈ cube (S.n + 1) := by
      have key : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
        intro i
        by_cases hi : i = G.j
        · rw [hi]
          set d := (v j₂ - (1 + s₂) / 2) / α with hd
          have hd1 : d * α = v j₂ - (1 + s₂) / 2 := div_mul_cancel₀ _ hα0
          have hv0 := hvc.1 j₂
          have hv1 := hvc.2 j₂
          simp only [Pi.zero_apply, Pi.one_apply] at hv0 hv1
          have hds : d * s₁ ≤ 0 := by
            have h1 : (d * s₁) * (α * s₁ * s₂) = (v j₂ - (1 + s₂) / 2) * s₂ := by
              have hss : s₁ * s₁ = 1 := by
                rcases hs₁2 with h | h <;> rw [h] <;> norm_num
              calc (d * s₁) * (α * s₁ * s₂) = (d * α) * s₂ * (s₁ * s₁) := by ring
                _ = _ := by rw [hss, hd1, mul_one]
            have h2 : (v j₂ - (1 + s₂) / 2) * s₂ ≤ 0 := by
              rcases hs₂2 with h | h <;> rw [h] <;> linarith
            by_contra hc
            have := mul_pos (not_le.1 hc) hsign
            rw [h1] at this
            linarith
          have huj2 := huj'
          have huj1 := huj.1
          have huj3 := huj.2
          rw [hβs] at huj2 huj1 huj3
          rcases hs₁2 with h | h <;> rw [h] at huj2 huj1 huj3 hds
          · constructor
            · linarith
            · linarith
          · constructor
            · linarith
            · linarith
        · exact ⟨(hui i hi).1.le, (hui i hi).2.le⟩
      exact ⟨fun i => (key i).1, fun i => (key i).2⟩
    have h2 := hT u ⟨hucube, hr3sub hub⟩
    refine ⟨u, ⟨hucube, hub⟩, ?_⟩
    have h3 : cc c₀ (S.kM c₀) (ci c₁ (S.kM c₁) u) = cc c₀ (S.kM c₀) x := by
      rw [h2.2, hTu]
    have h4 := congrArg (ci c₀ (S.kM c₀)) h3
    rwa [ci_cc c₀ _ (hΩsub (hBΩ u h2.1)), ci_cc c₀ _ hx2] at h4
  have hk : c₁.k = c₀.k := by rw [S.kM c₁, S.kM c₀]
  set g : Euc c₁.k →ₗ[ℝ] Euc c₁.k :=
    (castE (S.kM c₁).symm).toLinearMap ∘ₗ Lσ.linear ∘ₗ (castE (S.kM c₁)).toLinearMap with hg
  have hgerm : IsLinearGerm g c₁.map (fun x => castVec hk.symm (c₀.map x)) U z := by
    rintro x ⟨u, hu, rfl⟩
    have h1 := (hT u ⟨hu.1, hr3sub hu.2⟩).2
    have e1 : castE (S.kM c₁) (c₁.map (ci c₁ (S.kM c₁) u)) = u := cc_ci c₁ _ hu.1
    have e2 : castE (S.kM c₁) (c₁.map z) = q₃ := cc_ci c₁ _ hq₃c
    have e3 : Lσ.linear (u - q₃) =
        cc c₀ (S.kM c₀) (ci c₁ (S.kM c₁) u) - cc c₀ (S.kM c₀) z := by
      rw [← affine_sub, h1, hTq]
    change castE (S.kM c₁).symm (Lσ.linear (castE (S.kM c₁)
      (c₁.map (ci c₁ (S.kM c₁) u) - c₁.map z))) = _
    rw [map_sub, e1, e2, e3]
    rfl
  have hcoh := ε.coherent c₁ c₀ hk z U g hzU hUsub hUnhd hgerm
  have hdg : LinearMap.det g = LinearMap.det Lσ.linear := by
    rw [hg]
    exact LinearMap.det_conj Lσ.linear (castE (S.kM c₁).symm)
  rw [hdg] at hcoh
  have hD0 : LinearMap.det Lσ.linear ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo Lσ.linear hTinj)).ne_zero
  have hcone := cone_transfer Lσ.linear G.j j₂ G.b b₂ G.L.linear G.facet_linear hkerT hsign hD0
    G.drop_det_ne
  change ε.sign c₀ * facetSign j₂ b₂ *
      signOf (LinearMap.det (dropL j₂ ∘ₗ Lσ.linear ∘ₗ G.L.linear)) =
    ε.sign c₁ * facetSign G.j G.b * signOf (LinearMap.det (dropL G.j ∘ₗ G.L.linear))
  rw [hcoh, mul_assoc, mul_assoc, hcone, ← mul_assoc (signOf (LinearMap.det Lσ.linear)),
    Int.units_mul_self, one_mul, ← mul_assoc]

/-! ### Existence of germs and constancy of their sign -/

theorem exists_germ (c' : BallChart S.M'.carrier) (c₀ : BallChart S.M.carrier)
    {O : Set (Euc S.n)} (hO : IsOpen O) (hne : O.Nonempty) (hsub : O ⊆ openCube S.n)
    (hc₀ : ∀ y ∈ O, c₀.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' (S.kM' c') y))) :
    ∃ G : S.FGerm c', G.W ⊆ O := by
  have hOc := hsub.trans (openCube_subset_cube _)
  have hdom : ∀ y ∈ O, S.φ (ci c' (S.kM' c') y) ∈ c₀.dom := fun y hy =>
    mem_of_mem_nhdsWithin (S.φ_mem (S.ci_mem_carrier c' (hOc hy))) (hc₀ y hy)
  obtain ⟨W, hW, hWne, hWO, L, hL⟩ :=
    exists_affine_piece (S.pl_face c₀ c' hOc hdom) hO hne Subset.rfl
  obtain ⟨W', h1, h2, h3, j, b, h4⟩ := exists_facet hW hWne L (fun y hy => by
    rw [← hL hy]
    exact ⟨cc_mem_cube _ _ (hdom y (hWO hy)),
      S.face_not_open c₀ c' (hOc (hWO hy)) (hc₀ y (hWO hy))⟩)
  exact ⟨⟨c₀, j, b, W', h1, h2, h3.trans (hWO.trans hsub), L, fun y hy => hdom y (hWO (h3 hy)),
    fun y hy => hL (h3 hy), h4⟩, h3.trans hWO⟩

theorem exists_ball (c' : BallChart S.M'.carrier) {y : Euc S.n} (hy : y ∈ openCube S.n) :
    ∃ c₀ : BallChart S.M.carrier, ∃ r > 0, ball y r ⊆ openCube S.n ∧
      ∀ z ∈ ball y r, c₀.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' (S.kM' c') z)) := by
  obtain ⟨x, hx⟩ := S.ci_mem_carrier c' (openCube_subset_cube _ hy)
  set c₀ := chartAt S.hM (S.incl x)
  have h0 : c₀.dom ∈ 𝓝[S.M.carrier] (S.M.emb (S.incl x)) :=
    (mem_nhdsWithin_carrier S.hM _ _).2
      (mem_interior_iff_mem_nhds.1 (mem_interior_chartAt S.hM _))
  obtain ⟨Ω, hΩ, hxΩ, hsub⟩ := mem_nhdsWithin.1 h0
  have hcont : ContinuousOn (fun y => S.φ (ci c' (S.kM' c') y)) (openCube S.n) :=
    S.continuousOn_φ.comp ((continuousOn_ci c' _).mono (openCube_subset_cube _))
      (fun y hy => S.ci_mem_carrier c' (openCube_subset_cube _ hy))
  have ho := hcont.isOpen_inter_preimage (isOpen_openCube _) hΩ
  have hy' : y ∈ openCube S.n ∩ (fun y => S.φ (ci c' (S.kM' c') y)) ⁻¹' Ω := by
    refine ⟨hy, ?_⟩
    change S.φ (ci c' (S.kM' c') y) ∈ Ω
    rw [← hx, S.φ_emb]
    exact hxΩ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho y hy'
  exact ⟨c₀, r, hr, fun z hz => (hball hz).1, fun z hz =>
    mem_nhdsWithin.2 ⟨Ω, hΩ, (hball hz).2, hsub⟩⟩

theorem exists_germ' (c' : BallChart S.M'.carrier) {O : Set (Euc S.n)} (hO : IsOpen O)
    (hne : O.Nonempty) (hsub : O ⊆ openCube S.n) : ∃ G : S.FGerm c', G.W ⊆ O := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨c₀, r, hr, -, hnhd⟩ := S.exists_ball c' (hsub hy)
  obtain ⟨G, hG⟩ := S.exists_germ c' c₀ (hO.inter isOpen_ball) ⟨y, hy, mem_ball_self hr⟩
    (inter_subset_left.trans hsub) (fun z hz => hnhd z hz.2)
  exact ⟨G, hG.trans inter_subset_left⟩

theorem val_local (c' : BallChart S.M'.carrier) {y : Euc S.n} (hy : y ∈ openCube S.n)
    (ε : Orientation S.M.carrier) :
    ∃ r > 0, ball y r ⊆ openCube S.n ∧
      ∃ v : ℤˣ, ∀ G : S.FGerm c', (G.W ∩ ball y r).Nonempty → G.val ε = v := by
  obtain ⟨c₀, r, hr, hsub, hnhd⟩ := S.exists_ball c' hy
  have hBc := hsub.trans (openCube_subset_cube _)
  have hdom : ∀ z ∈ ball y r, S.φ (ci c' (S.kM' c') z) ∈ c₀.dom := fun z hz =>
    mem_of_mem_nhdsWithin (S.φ_mem (S.ci_mem_carrier c' (hBc hz))) (hnhd z hz)
  set p : Euc (S.n + 1) := fun _ => 1 / 2 with hp
  have hnorm : ∀ z ∈ ball y r, ‖S.face c₀ c' z - p‖ = 1 / 2 := by
    intro z hz
    have h1 : S.face c₀ c' z ∈ cube (S.n + 1) := cc_mem_cube _ _ (hdom z hz)
    have h2 := S.face_not_open c₀ c' (hBc hz) (hnhd z hz)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_) ?_
    · have h3 := h1.1 i
      have h4 := h1.2 i
      simp only [Pi.zero_apply, Pi.one_apply] at h3 h4
      rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
      simp only [hp]
      exact ⟨by linarith, by linarith⟩
    · simp only [openCube, mem_univ_pi, not_forall] at h2
      obtain ⟨i, hi⟩ := h2
      refine le_trans ?_ (norm_le_pi_norm (S.face c₀ c' z - p) i)
      have h3 := h1.1 i
      have h4 := h1.2 i
      simp only [Pi.zero_apply, Pi.one_apply] at h3 h4
      simp only [mem_Ioo, not_and_or, not_lt] at hi
      rw [Real.norm_eq_abs, Pi.sub_apply]
      simp only [hp]
      rcases hi with hi | hi
      · have : S.face c₀ c' z i = 0 := le_antisymm hi h3
        rw [this, le_abs]
        norm_num
      · have : S.face c₀ c' z i = 1 := le_antisymm h4 hi
        rw [this, le_abs]
        norm_num
  have hinj : ∀ z ∈ ball y r, ∀ z' ∈ ball y r, ∀ t t' : ℝ, 0 < t → 0 < t' →
      t • (S.face c₀ c' z - p) = t' • (S.face c₀ c' z' - p) → z = z' := by
    intro z hz z' hz' t t' ht ht' he
    have h1 := congrArg norm he
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg ht'.le, hnorm z hz,
      hnorm z' hz'] at h1
    have htt : t = t' := by linarith
    rw [← htt] at he
    have h2 := smul_right_injective (Euc (S.n + 1)) ht.ne' he
    exact S.face_injOn c₀ c' hBc hdom hz hz' (sub_left_injective h2)
  obtain ⟨s, hs⟩ := MFWellPosed.Sign.proved S.n (ball y r) isOpen_ball
    (convex_ball y r).isPreconnected p (S.face c₀ c') (S.pl_face c₀ c' hBc hdom) (fun z hz h => by
      have := hnorm z hz
      rw [h, sub_self, norm_zero] at this
      norm_num at this) hinj
  refine ⟨r, hr, hsub, ε.sign c₀ * s, fun G hG => ?_⟩
  have hW' : IsOpen (G.W ∩ ball y r) := G.isOpen.inter isOpen_ball
  obtain ⟨G₂, hc, hW₂, hval⟩ := S.transfer c'
    (G.restrict _ hW' hG inter_subset_left) c₀ (fun z hz => hnhd z hz.2)
  rw [← G.restrict_val _ hW' hG inter_subset_left ε, ← hval ε]
  obtain ⟨w, hw⟩ := G₂.nonempty
  have h := (hs G₂.W G₂.L G₂.isOpen (fun z hz => (hW₂ hz).2)
    (fun z hz => by rw [← hc]; exact G₂.eq z hz) w hw).2
  rw [det_cone_facet G₂.j _ _ G₂.facet_linear] at h
  have hj : (G₂.L w - p) G₂.j = (if G₂.b then 1 else -1) * (1 / 2) := by
    rw [Pi.sub_apply, G₂.facet w hw]
    simp only [hp]
    cases G₂.b <;> norm_num
  rw [hj, ← mul_assoc, signOf_mul (mul_ne_zero (facet_coeff_ne _ _) (by norm_num)) G₂.drop_det_ne]
    at h
  have h2 : signOf ((-1 : ℝ) ^ (G₂.j : ℕ) * (if G₂.b then 1 else -1) * (1 / 2)) =
      facetSign G₂.j G₂.b := by
    rw [facetSign_eq]
    refine signOf_eq_of_mul_pos ?_
    have h3 := mul_self_pos.2 (facet_coeff_ne G₂.j G₂.b)
    nlinarith
  rw [h2] at h
  unfold FGerm.val
  rw [hc, mul_assoc, h]

theorem val_const (c' : BallChart S.M'.carrier) (ε : Orientation S.M.carrier)
    (G G' : S.FGerm c') : G.val ε = G'.val ε := by
  have loc := fun y : openCube S.n => S.val_local c' y.2 ε
  choose r hr hball v hv using loc
  have step : ∀ y y' : openCube S.n, (ball y.1 (r y) ∩ ball y'.1 (r y')).Nonempty →
      v y = v y' := by
    intro y y' hne
    obtain ⟨H, hH⟩ := S.exists_germ' c' (isOpen_ball.inter isOpen_ball) hne
      (inter_subset_left.trans (hball y))
    obtain ⟨w, hw⟩ := H.nonempty
    rw [← hv y H ⟨w, hw, (hH hw).1⟩, ← hv y' H ⟨w, hw, (hH hw).2⟩]
  have hlc : IsLocallyConstant v := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    exact ⟨Subtype.val ⁻¹' ball y.1 (r y), isOpen_ball.preimage continuous_subtype_val,
      mem_ball_self (hr y), fun y' hy' => step y' y ⟨y'.1, mem_ball_self (hr y'), hy'⟩⟩
  have : PreconnectedSpace (openCube S.n) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_openCube S.n).isPreconnected
  have all : ∀ y y' : openCube S.n, v y = v y' := fun y y' =>
    hlc.apply_eq_of_preconnectedSpace y y'
  obtain ⟨y, hy⟩ := G.nonempty
  obtain ⟨y', hy'⟩ := G'.nonempty
  rw [hv ⟨y, G.sub hy⟩ G ⟨y, hy, mem_ball_self (hr _)⟩,
    hv ⟨y', G'.sub hy'⟩ G' ⟨y', hy', mem_ball_self (hr _)⟩]
  exact all _ _

/-! ### The induced orientation -/

theorem wellPosed (ε : Orientation S.M.carrier) :
    ∃! ε' : Orientation S.M'.carrier, IsFaceOrientation S.incl ε ε' := by
  have hex : ∀ c' : BallChart S.M'.carrier, ∃ G : S.FGerm c', G.W ⊆ openCube S.n := fun c' =>
    S.exists_germ' c' (isOpen_openCube _) ⟨_, half_mem_openCube _⟩ Subset.rfl
  choose G _ using hex
  set σ : BallChart S.M'.carrier → ℤˣ := fun c' => (G c').val ε with hσdef
  have hσ : ∀ c' (H : S.FGerm c'), H.val ε = σ c' := fun c' H => S.val_const c' ε H (G c')
  have hcoh : IsCoherentSign σ := by
    intro c₁ c₂ h z U g hz hUsub hUnhd hg
    obtain ⟨Ω, hΩ, hzΩ, hΩsub⟩ := mem_nhdsWithin.1 hUnhd
    have hk₁ := S.kM' c₁
    have hk₂ := S.kM' c₂
    obtain ⟨O, hO, hOne, hOc, hOΩ⟩ := exists_open_ci c₁ hk₁ (hUsub hz).1 hΩ hzΩ
    obtain ⟨H, hH⟩ := S.exists_germ' c₁ hO hOne hOc
    set g' : Euc S.n →ₗ[ℝ] Euc S.n := (castE hk₁).toLinearMap ∘ₗ g ∘ₗ (castE hk₁.symm).toLinearMap
      with hg'
    set yz := cc c₁ hk₁ z with hyz
    have hU : ∀ y ∈ H.W, ci c₁ hk₁ y ∈ U := fun y hy =>
      hΩsub ⟨hOΩ y (hH hy), S.ci_mem_carrier c₁ (H.sub_cube hy)⟩
    have hF : ∀ y ∈ H.W, cc c₂ hk₂ (ci c₁ hk₁ y) = g' (y - yz) + cc c₂ hk₂ z := by
      intro y hy
      have h1 := hg _ (hU y hy)
      have h2 := congrArg (castE hk₁) h1
      rw [map_sub (castE hk₁)] at h2
      have e1 : castE hk₁ (c₁.map (ci c₁ hk₁ y)) = y := cc_ci c₁ _ (H.sub_cube hy)
      have e2 : castE hk₁.symm (y - yz) = c₁.map (ci c₁ hk₁ y) - c₁.map z := by
        conv_lhs => rw [← e1]
        rfl
      have e3 : g' (y - yz) = cc c₂ hk₂ (ci c₁ hk₁ y) - cc c₂ hk₂ z := by
        change castE hk₁ (g (castE hk₁.symm (y - yz))) = _
        rw [e2]
        exact h2
      rw [e3, sub_add_cancel]
    have hinj : Function.Injective g' := by
      set F : Euc S.n →ᵃ[ℝ] Euc S.n :=
        g'.toAffineMap + AffineMap.const ℝ (Euc S.n) (cc c₂ hk₂ z - g' yz) with hFdef
      have hFlin : F.linear = g' := by
        refine LinearMap.ext fun v => ?_
        change g' v + 0 = g' v
        rw [add_zero]
      have hFv : ∀ y, F y = g' (y - yz) + cc c₂ hk₂ z := fun y => by
        change g' y + (cc c₂ hk₂ z - g' yz) = _
        rw [map_sub]
        abel
      rw [← hFlin]
      refine linear_injective_of_injOn H.isOpen H.nonempty fun y hy y' hy' he => ?_
      rw [hFv, hFv, ← hF y hy, ← hF y' hy'] at he
      have h1 := congrArg (ci c₂ hk₂) he
      rw [ci_cc c₂ _ (hUsub (hU y hy)).2, ci_cc c₂ _ (hUsub (hU y' hy')).2] at h1
      have h2 := congrArg (cc c₁ hk₁) h1
      rwa [cc_ci c₁ _ (H.sub_cube hy), cc_ci c₁ _ (H.sub_cube hy')] at h2
    set E := LinearEquiv.ofInjectiveEndo g' hinj with hE
    set Finv : Euc S.n →ᵃ[ℝ] Euc S.n := E.symm.toLinearMap.toAffineMap +
      AffineMap.const ℝ (Euc S.n) (yz - E.symm (cc c₂ hk₂ z)) with hFinv
    have hFinvlin : Finv.linear = E.symm.toLinearMap := by
      refine LinearMap.ext fun v => ?_
      change E.symm v + 0 = E.symm v
      rw [add_zero]
    have hFF : ∀ y, Finv (g' (y - yz) + cc c₂ hk₂ z) = y := fun y => by
      change E.symm (g' (y - yz) + cc c₂ hk₂ z) + (yz - E.symm (cc c₂ hk₂ z)) = y
      have : E.symm (g' (y - yz)) = y - yz := E.symm_apply_apply _
      rw [map_add, this]
      abel
    have hFF' : ∀ y', g' (Finv y' - yz) + cc c₂ hk₂ z = y' := fun y' => by
      have e : Finv y' - yz = E.symm (y' - cc c₂ hk₂ z) := by
        change E.symm y' + (yz - E.symm (cc c₂ hk₂ z)) - yz = _
        rw [map_sub]
        abel
      have : g' (E.symm (y' - cc c₂ hk₂ z)) = y' - cc c₂ hk₂ z := E.apply_symm_apply _
      rw [e, this, sub_add_cancel]
    set W' : Set (Euc S.n) := Finv ⁻¹' H.W with hW'
    have hW'o : IsOpen W' := H.isOpen.preimage Finv.continuous_of_finiteDimensional
    have hW'ne : W'.Nonempty := by
      obtain ⟨y, hy⟩ := H.nonempty
      exact ⟨g' (y - yz) + cc c₂ hk₂ z, by rw [hW', mem_preimage, hFF]; exact hy⟩
    have hback : ∀ y' ∈ W', y' = cc c₂ hk₂ (ci c₁ hk₁ (Finv y')) := fun y' hy' => by
      rw [hF _ hy', hFF']
    have hW'c : W' ⊆ openCube S.n := open_subset_openCube hW'o fun y' hy' => by
      rw [hback y' hy']
      exact cc_mem_cube _ _ (hUsub (hU _ hy')).2
    have hci : ∀ y' ∈ W', ci c₂ hk₂ y' = ci c₁ hk₁ (Finv y') := fun y' hy' => by
      conv_lhs => rw [hback y' hy']
      exact ci_cc c₂ _ (hUsub (hU _ hy')).2
    let H' : S.FGerm c₂ := ⟨H.c, H.j, H.b, W', hW'o, hW'ne, hW'c, H.L.comp Finv,
      fun y' hy' => by
        rw [hci y' hy']
        exact H.mem _ hy',
      fun y' hy' => by
        change cc H.c _ (S.φ (ci c₂ hk₂ y')) = H.L (Finv y')
        rw [hci y' hy']
        exact H.eq _ hy',
      fun y' hy' => H.facet _ hy'⟩
    have hval : H'.val ε = H.val ε * signOf (LinearMap.det g) := by
      have hlin : H'.L.linear = H.L.linear ∘ₗ E.symm.toLinearMap := by
        rw [← hFinvlin]
        rfl
      have hdg : LinearMap.det g' = LinearMap.det g := LinearMap.det_conj g (castE hk₁)
      have hdg0 : LinearMap.det g' ≠ 0 := (LinearEquiv.isUnit_det' E).ne_zero
      have hdE : LinearMap.det E.symm.toLinearMap = (LinearMap.det g')⁻¹ :=
        LinearEquiv.det_coe_symm E
      unfold FGerm.val
      change ε.sign H.c * facetSign H.j H.b * signOf (LinearMap.det (dropL H.j ∘ₗ H'.L.linear)) = _
      rw [hlin, ← LinearMap.comp_assoc, LinearMap.det_comp, hdE,
        signOf_mul H.drop_det_ne (inv_ne_zero hdg0), signOf_inv, hdg, ← mul_assoc]
    rw [← hσ c₂ H', ← hσ c₁ H, hval]
  refine ⟨⟨σ, hcoh⟩, ?_, ?_⟩
  · intro c c' h j b z U g hz hU hfac hg
    change σ c' = ε.sign c * facetSign j b * signOf (LinearMap.det g)
    have hk' := S.kM' c'
    have hk := S.kM c
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_induced S.M'.emb z U).1 hU
    obtain ⟨Ω, hΩV, hΩ, hzΩ⟩ := _root_.mem_nhds_iff.1 hV
    obtain ⟨O, hO, hOne, hOc, hOΩ⟩ := exists_open_ci c' hk' (hfac z hz).1 hΩ hzΩ
    have pts : ∀ y ∈ O, ∃ x ∈ U, S.M'.emb x = ci c' hk' y := by
      intro y hy
      obtain ⟨x, hx⟩ := S.ci_mem_carrier c' (openCube_subset_cube _ (hOc hy))
      refine ⟨x, hVU (hΩV ?_), hx⟩
      rw [hx]
      exact hOΩ y hy
    set j' : Fin (S.n + 1) := Fin.cast hk j with hj'
    set β : ℝ := if b then 1 else 0 with hβ
    set g' : Euc S.n →ₗ[ℝ] Euc S.n := (castE hk').toLinearMap ∘ₗ g ∘ₗ (castE hk'.symm).toLinearMap
      with hg'
    set yz := cc c' hk' (S.M'.emb z) with hyz
    set dz := dropL j' (cc c hk (S.M.emb (S.incl z))) with hdz
    set L : Euc S.n →ᵃ[ℝ] Euc (S.n + 1) := (insL j' ∘ₗ g').toAffineMap +
      AffineMap.const ℝ (Euc S.n) (Fin.insertNth (α := fun _ => ℝ) j' β (dz - g' yz)) with hL
    have hLlin : L.linear = insL j' ∘ₗ g' := by
      refine LinearMap.ext fun v => ?_
      change insL j' (g' v) + 0 = insL j' (g' v)
      rw [add_zero]
    have hLj : ∀ y, L y j' = β := fun y => by
      change insL j' (g' y) j' + (Fin.insertNth (α := fun _ => ℝ) j' β (dz - g' yz)) j' = β
      rw [insL_same, Fin.insertNth_apply_same, zero_add]
    have hLk : ∀ y k, L y (j'.succAbove k) = (dz + g' (y - yz)) k := fun y k => by
      change insL j' (g' y) (j'.succAbove k) +
        (Fin.insertNth (α := fun _ => ℝ) j' β (dz - g' yz)) (j'.succAbove k) = _
      rw [insL_succAbove, Fin.insertNth_apply_succAbove, map_sub]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hfacet : ∀ y ∈ O, ∃ x : S.M'.space, S.M'.emb x = ci c' hk' y ∧
        S.M.emb (S.incl x) ∈ c.dom ∧ cc c hk (S.M.emb (S.incl x)) = L y := by
      intro y hy
      obtain ⟨x, hxU, hx⟩ := pts y hy
      refine ⟨x, hx, (hfac x hxU).2.1, ?_⟩
      have h1 := congrArg (castE hk') (hg x hxU)
      have e1 : castE hk' (c'.map (S.M'.emb x)) = y := by
        rw [hx]
        exact cc_ci c' _ (openCube_subset_cube _ (hOc hy))
      have e2 : castE hk'.symm (y - yz) = c'.map (S.M'.emb x) - c'.map (S.M'.emb z) := by
        conv_lhs => rw [← e1]
        rfl
      have e3 : g' (y - yz) = dropL j' (cc c hk (S.M.emb (S.incl x))) - dz := by
        change castE hk' (g (castE hk'.symm (y - yz))) = _
        rw [e2, h1, map_sub]
        congr 1
        · exact castVec_dropCoord h hk' hk j _
        · exact castVec_dropCoord h hk' hk j _
      funext i
      refine Fin.succAboveCases j' ?_ (fun k => ?_) i
      · rw [hLj]
        exact (hfac x hxU).2.2
      · rw [hLk, e3, add_sub_cancel]
        rfl
    have hmem : ∀ y ∈ O, S.φ (ci c' hk' y) ∈ c.dom := by
      intro y hy
      obtain ⟨x, hx, hxc, -⟩ := hfacet y hy
      rw [← hx, S.φ_emb]
      exact hxc
    have heq : ∀ y ∈ O, S.face c c' y = L y := by
      intro y hy
      obtain ⟨x, hx, -, hxc⟩ := hfacet y hy
      unfold face
      rw [← hx, S.φ_emb]
      exact hxc
    let H : S.FGerm c' := ⟨c, j', b, O, hO, hOne, hOc, L, hmem, heq, fun y _ => hLj y⟩
    rw [← hσ c' H]
    have hd : dropL j' ∘ₗ L.linear = g' := by
      rw [hLlin]
      refine LinearMap.ext fun v => ?_
      exact dropL_insL j' (g' v)
    have hdg : LinearMap.det g' = LinearMap.det g := LinearMap.det_conj g (castE hk')
    change ε.sign c * facetSign j' b * signOf (LinearMap.det (dropL j' ∘ₗ L.linear)) = _
    rw [hd, hdg]
    rfl
  · intro ε' hε'
    refine orientation_ext fun c' => ?_
    change ε'.sign c' = σ c'
    have hk' := S.kM' c'
    obtain ⟨x₀, hx₀, hx₀nhd⟩ := c'.exists_nhd
    obtain ⟨Ω, hΩ, hx₀Ω, hΩsub⟩ := mem_nhdsWithin.1 hx₀nhd
    have hx₀dom : x₀ ∈ c'.dom := hΩsub ⟨hx₀Ω, hx₀⟩
    obtain ⟨O, hO, hOne, hOc, hOΩ⟩ := exists_open_ci c' hk' hx₀dom hΩ hx₀Ω
    obtain ⟨H, hH⟩ := S.exists_germ' c' hO hOne hOc
    rw [← hσ c' H]
    have hk := S.kM H.c
    have h : H.c.k = c'.k + 1 := by rw [hk, hk']
    set j : Fin H.c.k := Fin.cast hk.symm H.j with hj
    have hjj : Fin.cast hk j = H.j := Fin.ext rfl
    set gE := dropL H.j ∘ₗ H.L.linear with hgE
    set g : Euc c'.k →ₗ[ℝ] Euc c'.k :=
      (castE hk'.symm).toLinearMap ∘ₗ gE ∘ₗ (castE hk').toLinearMap with hg
    set U : Set S.M'.space := S.M'.emb ⁻¹' Ω ∩
      (fun x => cc c' hk' (S.M'.emb x)) ⁻¹' H.W with hU
    have hemb : Continuous S.M'.emb := (emb_isEmbedding S.hM').continuous
    have hdomΩ : ∀ x, S.M'.emb x ∈ Ω → S.M'.emb x ∈ c'.dom := fun x hx =>
      hΩsub ⟨hx, mem_range_self x⟩
    have hUo : IsOpen U := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (hΩ.preimage hemb) H.isOpen
      exact (continuousOn_cc c' hk').comp hemb.continuousOn hdomΩ
    obtain ⟨w, hw⟩ := H.nonempty
    obtain ⟨z, hz⟩ := S.ci_mem_carrier c' (H.sub_cube hw)
    have hzU : z ∈ U := by
      refine ⟨?_, ?_⟩
      · change S.M'.emb z ∈ Ω
        rw [hz]
        exact hOΩ w (hH hw)
      · change cc c' hk' (S.M'.emb z) ∈ H.W
        rw [hz, cc_ci c' _ (H.sub_cube hw)]
        exact hw
    have facts : ∀ x ∈ U, S.M'.emb x ∈ c'.dom ∧ S.M.emb (S.incl x) ∈ H.c.dom ∧
        cc H.c hk (S.M.emb (S.incl x)) = H.L (cc c' hk' (S.M'.emb x)) := by
      intro x hx
      set y := cc c' hk' (S.M'.emb x) with hy
      have hyW : y ∈ H.W := hx.2
      have hci : ci c' hk' y = S.M'.emb x := ci_cc c' _ (hdomΩ x hx.1)
      have h1 := H.mem y hyW
      have h2 := H.eq y hyW
      unfold face at h2
      rw [hci, S.φ_emb] at h1 h2
      exact ⟨hdomΩ x hx.1, h1, h2⟩
    have hfac : ∀ x ∈ U, S.M'.emb x ∈ c'.dom ∧ S.M.emb (S.incl x) ∈ H.c.dom ∧
        H.c.map (S.M.emb (S.incl x)) j = if H.b then 1 else 0 := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := facts x hx
      refine ⟨h1, h2, ?_⟩
      have h4 := congrFun h3 H.j
      rw [H.facet (cc c' hk' (S.M'.emb x)) hx.2] at h4
      exact h4
    have hgerm : IsLinearGerm g (fun x => c'.map (S.M'.emb x))
        (fun x => dropCoord h j (H.c.map (S.M.emb (S.incl x)))) U z := by
      intro x hx
      apply (castE hk').injective
      have e1 : castE hk' (c'.map (S.M'.emb x) - c'.map (S.M'.emb z)) =
          cc c' hk' (S.M'.emb x) - cc c' hk' (S.M'.emb z) := rfl
      have e2 : ∀ x ∈ U, castE hk' (dropCoord h j (H.c.map (S.M.emb (S.incl x)))) =
          dropL H.j (H.L (cc c' hk' (S.M'.emb x))) := by
        intro x hx
        rw [← hjj, ← (facts x hx).2.2]
        exact castVec_dropCoord h hk' hk j _
      have e3 : castE hk' (g (c'.map (S.M'.emb x) - c'.map (S.M'.emb z))) =
          gE (castE hk' (c'.map (S.M'.emb x) - c'.map (S.M'.emb z))) := by
        change castE hk' (castE hk'.symm (gE (castE hk' _))) = _
        rfl
      rw [e3, e1, map_sub (castE hk'), e2 x hx, e2 z hzU]
      change dropL H.j (H.L.linear (_ - _)) = _
      rw [← affine_sub, map_sub]
    have key := hε' H.c c' h j H.b z U g hzU (hUo.mem_nhds hzU) hfac hgerm
    have hdg : LinearMap.det g = LinearMap.det gE := LinearMap.det_conj gE (castE hk'.symm)
    rw [key, hdg]
    rfl

end Setup

/-! ### The theorem -/

theorem proved : FaceOrientationWellPosed := by
  intro I Y i s hdim ε
  have hM := Y.valid.1 i
  have hM' := Y.valid.1 (Y.child i s)
  obtain ⟨hinj, -, ⟨e, he⟩, hstrat, hdimσ, hpl, -⟩ := Y.valid.2 i s
  have hbd : ∀ x, ¬ IsPLInteriorPoint (Y.obj i).topDim (Y.obj i).carrier
      ((Y.obj i).emb (Y.incl i s x)) := by
    intro x hint
    have hs : s ≠ (Y.obj i).top := by
      intro hs
      have h1 : (e (Y.obj (Y.child i s)).top : (Y.obj i).S) = s := by
        refine le_antisymm (e (Y.obj (Y.child i s)).top).2 ?_
        have h2 := e.monotone (hM'.2.2.2.1 (e.symm ⟨s, le_rfl⟩))
        rw [e.apply_symm_apply] at h2
        exact h2
      have h3 := hdimσ (Y.obj (Y.child i s)).top
      rw [← he, h1] at h3
      have h4 := congrArg (Y.obj i).dim hs
      unfold PLCellsData.topDim at hdim
      omega
    have htop : (Y.obj i).strat (Y.incl i s x) = (Y.obj i).top := by
      have h := ((hM.2.2.2.2 (Y.obj i).top).2.2.2 (Y.incl i s x)).1
      have e1 : (Y.obj i).closedFace (Y.obj i).top = univ :=
        eq_univ_of_forall fun x => hM.2.2.2.1 _
      rw [e1, image_univ] at h
      exact h ⟨mem_univ _, hint⟩
    have hle : (Y.obj i).strat (Y.incl i s x) ≤ s := by
      rw [hstrat, ← he]
      exact (e _).2
    rw [htop] at hle
    exact hs (le_antisymm (hM.2.2.2.1 s) hle)
  exact Setup.wellPosed ⟨Y.obj i, Y.obj (Y.child i s), Y.incl i s, hM, hM', hinj, hpl, hbd, hdim⟩ ε

end ImplicitAtlas.Full.EQ.MFWellPosed.Face

end
