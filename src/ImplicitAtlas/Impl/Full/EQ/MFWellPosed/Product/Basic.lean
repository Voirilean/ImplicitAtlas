import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Sign.Basic
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Product.Chart

/-!
# The product orientation of PL manifolds with cells exists and is unique

A ball chart `c` of `M × M'` is compared with product charts through germs: an open piece of the
open cube of `c` on which the passage to the product chart is affine.  All germs give the same
sign, by the constancy of the orientation of injective PL maps and connectedness of the cube.
-/

noncomputable section

open Set Filter Topology Metric

namespace ImplicitAtlas.Full.EQ.MFWellPosed.Product

open Classical

/-! ### Signs -/

theorem signOf_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : signOf (a * b) = signOf a * signOf b := by
  unfold signOf
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.2 h.le), if_neg (not_lt.2 h'.le)]
    decide
  · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.2 h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.2 h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

theorem signOf_inv (a : ℝ) : signOf a⁻¹ = signOf a := by
  unfold signOf
  by_cases h : 0 < a
  · rw [if_pos h, if_pos (inv_pos.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (inv_pos.1 h'))]

/-! ### Splitting coordinates -/

/-- Reindexing along an equality of dimensions. -/
def castE {a b : ℕ} (h : a = b) : Euc a ≃ₗ[ℝ] Euc b where
  toFun := castVec h
  invFun := castVec h.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    subst h
    rfl
  right_inv v := by
    subst h
    rfl

theorem castE_apply {a b : ℕ} (h : a = b) (v : Euc a) : castE h v = castVec h v := rfl

/-- The splitting of the coordinates of `ℝ^k` into the first `a` and the last `b`. -/
def splitE {k a b : ℕ} (h : k = a + b) : Euc k ≃ₗ[ℝ] Euc a × Euc b where
  toFun w := (fun i => w (Fin.cast h.symm (Fin.castAdd b i)),
    fun j => w (Fin.cast h.symm (Fin.natAdd a j)))
  invFun p := castVec h.symm (Fin.append p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by
    subst h
    funext i
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i <;> simp [castVec]
  right_inv p := by
    subst h
    ext i <;> simp [castVec]

theorem splitE_symm_apply {k a b : ℕ} (h : k = a + b) (u : Euc a) (v : Euc b) :
    (splitE h).symm (u, v) = castVec h.symm (Fin.append u v) := rfl

theorem splitE_symm_cast {k a b a' b' : ℕ} (h : k = a + b) (h' : k = a' + b') (ha : a' = a)
    (hb : b' = b) (u : Euc a') (v : Euc b') :
    (splitE h').symm (u, v) = (splitE h).symm (castE ha u, castE hb v) := by
  subst ha hb
  rfl

/-! ### Affine equivalences -/

/-- An affine endomorphism with injective linear part, as an affine equivalence. -/
def affE {k : ℕ} (L : Euc k →ᵃ[ℝ] Euc k) (hL : Function.Injective L.linear) :
    Euc k ≃ᵃ[ℝ] Euc k :=
  (LinearEquiv.ofInjectiveEndo L.linear hL).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Euc k) (L 0))

theorem affE_apply {k : ℕ} (L : Euc k →ᵃ[ℝ] Euc k) (hL : Function.Injective L.linear)
    (w : Euc k) : affE L hL w = L w := by
  change L 0 +ᵥ L.linear w = L w
  rw [vadd_eq_add, ← affine_add, zero_add]

/-- An affine equivalence of `ℝ^k` as a homeomorphism. -/
def affHomeo {k : ℕ} (E : Euc k ≃ᵃ[ℝ] Euc k) : Euc k ≃ₜ Euc k where
  toEquiv := E.toEquiv
  continuous_toFun := E.toAffineMap.continuous_of_finiteDimensional
  continuous_invFun := E.symm.toAffineMap.continuous_of_finiteDimensional

theorem isOpen_affE_image {k : ℕ} (E : Euc k ≃ᵃ[ℝ] Euc k) {W : Set (Euc k)} (hW : IsOpen W) :
    IsOpen (E '' W) := (affHomeo E).isOpenMap W hW

theorem surjective_of_open_image {k : ℕ} (g : Euc k →ₗ[ℝ] Euc k) {O : Set (Euc k)}
    (hO : IsOpen O) {a b : Euc k} (ha : a ∈ O) (h : ∀ y ∈ O, ∃ v, g v = y - b) :
    Function.Surjective g := by
  have h0 : ∀ w ∈ O, (LinearMap.range g).mkQ (w - a) = 0 := fun w hw => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨v, hv⟩ := h w hw
    obtain ⟨v', hv'⟩ := h a ha
    refine ⟨v - v', ?_⟩
    rw [map_sub, hv, hv']
    abel
  intro z
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO a ha
  set t : ℝ := r / (2 * (‖z‖ + 1)) with ht
  have htpos : 0 < t := div_pos hr (by positivity)
  have hmem : a + t • z ∈ O := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
    have h1 : t * (‖z‖ + 1) = r / 2 := by
      rw [ht]
      field_simp
      ring
    have h2 : t * ‖z‖ ≤ t * (‖z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
    linarith
  have h1 := h0 _ hmem
  rw [add_sub_cancel_left, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨v, hv⟩ := h1
  exact ⟨t⁻¹ • v, by rw [map_smul, hv, inv_smul_smul₀ htpos.ne']⟩

theorem det_prodMap_euc {a b : ℕ} (f : Euc a →ₗ[ℝ] Euc a) (g : Euc b →ₗ[ℝ] Euc b) :
    LinearMap.det (f.prodMap g) = LinearMap.det f * LinearMap.det g := by
  set b₁ := Pi.basisFun ℝ (Fin a) with hb₁
  set b₂ := Pi.basisFun ℝ (Fin b) with hb₂
  have h : LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂) (f.prodMap g) =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ f) 0 0 (LinearMap.toMatrix b₂ b₂ g) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inl, Basis.prod_repr_inr]
  rw [← LinearMap.det_toMatrix (b₁.prod b₂), h, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-! ### The cone determinant -/

/-- `x ↦ (1, x)`. -/
def consOne (k : ℕ) : Euc k →ᵃ[ℝ] Euc (k + 1) where
  toFun x := Fin.cons 1 x
  linear :=
    { toFun := fun x => Fin.cons 0 x
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun r x => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  map_vadd' p v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem det_cone {k : ℕ} (a : Euc k) (A : Euc k →ₗ[ℝ] Euc k) :
    LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).smulRight
        (Fin.cons 1 a : Euc (k + 1)) +
      ((consOne k).linear.comp A).comp (LinearMap.funLeft ℝ ℝ Fin.succ)) = LinearMap.det A := by
  set F : Euc (k + 1) →ₗ[ℝ] Euc (k + 1) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).smulRight
        (Fin.cons 1 a : Euc (k + 1)) +
      ((consOne k).linear.comp A).comp (LinearMap.funLeft ℝ ℝ Fin.succ) with hF
  have happ : ∀ h : Euc (k + 1), F h = h 0 • (Fin.cons 1 a : Euc (k + 1)) +
      Fin.cons 0 (A (fun i => h i.succ)) := fun h => rfl
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix' (f := A), Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · have h00 : LinearMap.toMatrix' F 0 0 = 1 := by
      rw [LinearMap.toMatrix'_apply, happ]
      simp
    have hsub : (LinearMap.toMatrix' F).submatrix Fin.succ (Fin.succAbove 0) =
        LinearMap.toMatrix' A := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, LinearMap.toMatrix'_apply,
        LinearMap.toMatrix'_apply, happ]
      have h1 : (fun i => (fun j' => if j' = Fin.succ j then (1 : ℝ) else 0) i.succ) =
          fun i => if i = j then (1 : ℝ) else 0 := by
        funext i
        simp [Fin.succ_inj]
      simp [h1, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
    rw [h00, hsub]
    simp
  · intro j _ hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    have h0 : LinearMap.toMatrix' F 0 i.succ = 0 := by
      rw [LinearMap.toMatrix'_apply, happ]
      simp [(Fin.succ_ne_zero i).symm]
    rw [h0, mul_zero, zero_mul]
  · simp

/-! ### The product of two PL manifolds with cells -/

section Prod

variable {M M' : PLCellsData}

theorem isPLManifold_carrier (hM : M.IsPLCells) : IsPLManifold M.topDim M.carrier := by
  have h := (hM.2.2.2.2 M.top).2.2.1
  have e : M.closedFace M.top = univ := eq_univ_of_forall fun x => hM.2.2.2.1 _
  rw [e, image_univ] at h
  exact h

theorem emb_isEmbedding (hM : M.IsPLCells) : IsEmbedding M.emb := ⟨⟨rfl⟩, hM.1⟩

theorem mem_nhdsWithin_carrier (hM : M.IsPLCells) (x : M.space) (S : Set (Euc M.amb)) :
    S ∈ 𝓝[M.carrier] (M.emb x) ↔ M.emb ⁻¹' S ∈ 𝓝 x := by
  unfold PLCellsData.carrier
  rw [← (emb_isEmbedding hM).map_nhds_eq x]
  rfl

/-- A ball chart of `M` around a point. -/
def chartAt (hM : M.IsPLCells) (x : M.space) : BallChart M.carrier :=
  manifoldChart (isPLManifold_carrier hM) (M.emb x) (mem_range_self x)

theorem mem_interior_chartAt (hM : M.IsPLCells) (x : M.space) :
    x ∈ interior (M.emb ⁻¹' (chartAt hM x).dom) :=
  mem_interior_iff_mem_nhds.2 ((mem_nhdsWithin_carrier hM x _).1
    (manifoldChart_nhd (isPLManifold_carrier hM) (M.emb x) (mem_range_self x)))

theorem chart_k (hM : M.IsPLCells) (c : BallChart M.carrier) : c.k = M.topDim :=
  chart_dim (isPLManifold_carrier hM) c

/-- Juxtaposition as a homeomorphism. -/
def appendHomeo (a b : ℕ) : (Euc a × Euc b) ≃ₜ Euc (a + b) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))
  left_inv p := by
    ext i <;> simp
  right_inv w := by
    funext i
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply x).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply y).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun _ => continuous_apply _).prod_mk (continuous_pi fun _ => continuous_apply _)

/-- The embedding of the product. -/
def pe (M M' : PLCellsData) (p : M.space × M'.space) : Euc (M.amb + M'.amb) :=
  Fin.append (M.emb p.1) (M'.emb p.2)

theorem pe_isEmbedding (hM : M.IsPLCells) (hM' : M'.IsPLCells) : IsEmbedding (pe M M') :=
  (appendHomeo M.amb M'.amb).isEmbedding.comp
    ((emb_isEmbedding hM).prodMap (emb_isEmbedding hM'))

theorem pe_injective (hM : M.IsPLCells) (hM' : M'.IsPLCells) : Function.Injective (pe M M') :=
  (pe_isEmbedding hM hM').injective

theorem carrier_prod : (M.prod M').carrier = range (pe M M') := rfl

/-- First and second block of the ambient coordinates of the product. -/
def π₁ (M M' : PLCellsData) : Euc (M.amb + M'.amb) →ₗ[ℝ] Euc M.amb :=
  (LinearMap.fst ℝ _ _).comp (splitE rfl).toLinearMap

def π₂ (M M' : PLCellsData) : Euc (M.amb + M'.amb) →ₗ[ℝ] Euc M'.amb :=
  (LinearMap.snd ℝ _ _).comp (splitE rfl).toLinearMap

theorem π₁_pe (x : M.space × M'.space) : π₁ M M' (pe M M' x) = M.emb x.1 := by
  funext i
  change Fin.append (M.emb x.1) (M'.emb x.2) (Fin.cast rfl (Fin.castAdd M'.amb i)) = M.emb x.1 i
  simp

theorem π₂_pe (x : M.space × M'.space) : π₂ M M' (pe M M' x) = M'.emb x.2 := by
  funext i
  change Fin.append (M.emb x.1) (M'.emb x.2) (Fin.cast rfl (Fin.natAdd M.amb i)) = M'.emb x.2 i
  simp

/-- The product of the two charts, read in `ℝ^k`. -/
def qmap {k : ℕ} (c₁ : BallChart M.carrier) (c₂ : BallChart M'.carrier) (h : k = c₁.k + c₂.k)
    (x : M.space × M'.space) : Euc k :=
  (splitE h).symm (c₁.map (M.emb x.1), c₂.map (M'.emb x.2))

theorem qmap_injective (hM : M.IsPLCells) (hM' : M'.IsPLCells) {k : ℕ} (c₁ : BallChart M.carrier)
    (c₂ : BallChart M'.carrier) (h : k = c₁.k + c₂.k) {x x' : M.space × M'.space}
    (h1 : M.emb x.1 ∈ c₁.dom) (h2 : M'.emb x.2 ∈ c₂.dom) (h1' : M.emb x'.1 ∈ c₁.dom)
    (h2' : M'.emb x'.2 ∈ c₂.dom) (hq : qmap c₁ c₂ h x = qmap c₁ c₂ h x') : x = x' := by
  have := (splitE h).symm.injective hq
  rw [Prod.mk.injEq] at this
  exact Prod.ext (hM.1 (cmap_injOn c₁ h1 h1' this.1)) (hM'.1 (cmap_injOn c₂ h2 h2' this.2))

/-- The product chart map as a function of the cube coordinates of a chart of the product. -/
def Fq (c : BallChart (M.prod M').carrier) (c₁ : BallChart M.carrier) (c₂ : BallChart M'.carrier)
    (h : c.k = c₁.k + c₂.k) (y : Euc c.k) : Euc c.k :=
  (splitE h).symm (c₁.map (π₁ M M' (cinv c y)), c₂.map (π₂ M M' (cinv c y)))

theorem Fq_eq_qmap (c : BallChart (M.prod M').carrier) (c₁ : BallChart M.carrier)
    (c₂ : BallChart M'.carrier) (h : c.k = c₁.k + c₂.k) {y : Euc c.k} {x : M.space × M'.space}
    (hx : pe M M' x = cinv c y) : Fq c c₁ c₂ h y = qmap c₁ c₂ h x := by
  unfold Fq qmap
  rw [← hx, π₁_pe, π₂_pe]

/-- The condition that the points of `O` lie over the interiors of the two chart domains. -/
def Over (c : BallChart (M.prod M').carrier) (c₁ : BallChart M.carrier)
    (c₂ : BallChart M'.carrier) (O : Set (Euc c.k)) : Prop :=
  ∀ y ∈ O, ∃ x : M.space × M'.space, pe M M' x = cinv c y ∧
    x.1 ∈ interior (M.emb ⁻¹' c₁.dom) ∧ x.2 ∈ interior (M'.emb ⁻¹' c₂.dom)

theorem pl_pair (c : BallChart (M.prod M').carrier) (c₁ : BallChart M.carrier)
    (c₂ : BallChart M'.carrier) {O : Set (Euc c.k)} (hO : O ⊆ cube c.k) (hover : Over c c₁ c₂ O) :
    IsPLMap (Subtype.val : O → Euc c.k)
      (fun y => Fin.append (c₁.map (π₁ M M' (cinv c y.1))) (c₂.map (π₂ M M' (cinv c y.1)))) := by
  have h1 : ∀ y ∈ O, π₁ M M' (cinv c y) ∈ c₁.dom := fun y hy => by
    obtain ⟨x, hx, hx1, -⟩ := hover y hy
    rw [← hx, π₁_pe]
    exact interior_subset (s := M.emb ⁻¹' c₁.dom) hx1
  have h2 : ∀ y ∈ O, π₂ M M' (cinv c y) ∈ c₂.dom := fun y hy => by
    obtain ⟨x, hx, -, hx2⟩ := hover y hy
    rw [← hx, π₂_pe]
    exact interior_subset (s := M'.emb ⁻¹' c₂.dom) hx2
  have p1 : IsPLMap (Subtype.val : O → Euc c.k) (fun y => π₁ M M' (cinv c y.1)) :=
    pl_affine (pl_mono hO (pl_cinv c)) (π₁ M M').toAffineMap
  have p2 : IsPLMap (Subtype.val : O → Euc c.k) (fun y => π₂ M M' (cinv c y.1)) :=
    pl_affine (pl_mono hO (pl_cinv c)) (π₂ M M').toAffineMap
  exact pl_append (pl_comp (g := c₁.map) p1 (pl_cmap c₁) h1) (pl_comp (g := c₂.map) p2 (pl_cmap c₂) h2)

theorem pl_Fq (c : BallChart (M.prod M').carrier) (c₁ : BallChart M.carrier)
    (c₂ : BallChart M'.carrier) (h : c.k = c₁.k + c₂.k) {O : Set (Euc c.k)} (hO : O ⊆ cube c.k)
    (hover : Over c c₁ c₂ O) :
    IsPLMap (Subtype.val : O → Euc c.k) (fun y => Fq c c₁ c₂ h y.1) :=
  pl_affine (pl_pair c c₁ c₂ hO hover) (castE h.symm).toLinearMap.toAffineMap

theorem Fq_injOn (hM : M.IsPLCells) (hM' : M'.IsPLCells) (c : BallChart (M.prod M').carrier)
    (c₁ : BallChart M.carrier) (c₂ : BallChart M'.carrier) (h : c.k = c₁.k + c₂.k)
    {O : Set (Euc c.k)} (hO : O ⊆ cube c.k) (hover : Over c c₁ c₂ O) :
    InjOn (Fq c c₁ c₂ h) O := by
  intro y hy y' hy' he
  obtain ⟨x, hx, hx1, hx2⟩ := hover y hy
  obtain ⟨x', hx', hx1', hx2'⟩ := hover y' hy'
  rw [Fq_eq_qmap c c₁ c₂ h hx, Fq_eq_qmap c c₁ c₂ h hx'] at he
  have := qmap_injective hM hM' c₁ c₂ h (interior_subset (s := M.emb ⁻¹' c₁.dom) hx1)
    (interior_subset (s := M'.emb ⁻¹' c₂.dom) hx2) (interior_subset (s := M.emb ⁻¹' c₁.dom) hx1')
    (interior_subset (s := M'.emb ⁻¹' c₂.dom) hx2') he
  refine cinv_injOn c (hO hy) (hO hy') ?_
  rw [← hx, ← hx', this]

/-- Around a point of the open cube the points stay over the interiors of charts chosen at the
image point. -/
theorem exists_over (hM : M.IsPLCells) (hM' : M'.IsPLCells) (c : BallChart (M.prod M').carrier)
    {y : Euc c.k} (hy : y ∈ openCube c.k) (c₁ : BallChart M.carrier) (c₂ : BallChart M'.carrier)
    (x : M.space × M'.space) (hx : pe M M' x = cinv c y)
    (hx1 : x.1 ∈ interior (M.emb ⁻¹' c₁.dom)) (hx2 : x.2 ∈ interior (M'.emb ⁻¹' c₂.dom)) :
    ∃ O : Set (Euc c.k), IsOpen O ∧ y ∈ O ∧ O ⊆ openCube c.k ∧ Over c c₁ c₂ O := by
  obtain ⟨Ω, hΩ, hpre⟩ := (pe_isEmbedding hM hM').isInducing.isOpen_iff.1
    ((isOpen_interior (s := M.emb ⁻¹' c₁.dom)).prod (isOpen_interior (s := M'.emb ⁻¹' c₂.dom)))
  refine ⟨openCube c.k ∩ cinv c ⁻¹' Ω, isOpen_openCube_cinv c hΩ, ⟨hy, ?_⟩, inter_subset_left,
    fun y' hy' => ?_⟩
  · have : x ∈ pe M M' ⁻¹' Ω := by
      rw [hpre]
      exact ⟨hx1, hx2⟩
    rw [mem_preimage, ← hx]
    exact this
  · have hdom : cinv c y' ∈ (M.prod M').carrier :=
      c.dom_subset (cinv_mem_dom c (openCube_subset_cube _ hy'.1))
    obtain ⟨x', hx'⟩ : ∃ x', pe M M' x' = cinv c y' := hdom
    have : x' ∈ pe M M' ⁻¹' Ω := by
      rw [mem_preimage, hx']
      exact hy'.2
    rw [hpre] at this
    exact ⟨x', hx', this.1, this.2⟩

theorem exists_point (c : BallChart (M.prod M').carrier) {y : Euc c.k} (hy : y ∈ cube c.k) :
    ∃ x : M.space × M'.space, pe M M' x = cinv c y :=
  c.dom_subset (cinv_mem_dom c hy)

/-- Every ball chart of the product has the sum of the dimensions. -/
theorem prod_k (hM : M.IsPLCells) (hM' : M'.IsPLCells) (c : BallChart (M.prod M').carrier) :
    c.k = M.topDim + M'.topDim := by
  have hle : c.k ≤ M.topDim + M'.topDim := by
    have hy := half_mem_openCube c.k
    obtain ⟨x, hx⟩ := exists_point c (openCube_subset_cube _ hy)
    set c₁ := chartAt hM x.1
    set c₂ := chartAt hM' x.2
    obtain ⟨O, hO, hyO, hsub, hover⟩ := exists_over hM hM' c hy c₁ c₂ x hx
      (mem_interior_chartAt hM x.1) (mem_interior_chartAt hM' x.2)
    have hcube := hsub.trans (openCube_subset_cube _)
    have h := dim_le_of_pl_injOn hO ⟨_, hyO⟩ (b := c₁.k + c₂.k)
      (f := fun y => Fin.append (c₁.map (π₁ M M' (cinv c y))) (c₂.map (π₂ M M' (cinv c y))))
      (pl_pair c c₁ c₂ hcube hover) (fun y hy y' hy' he => by
        obtain ⟨x, hx, hx1, hx2⟩ := hover y hy
        obtain ⟨x', hx', hx1', hx2'⟩ := hover y' hy'
        dsimp only at he
        rw [← hx, ← hx', π₁_pe, π₁_pe, π₂_pe, π₂_pe] at he
        have h2 := (appendHomeo c₁.k c₂.k).injective
          (a₁ := (c₁.map (M.emb x.1), c₂.map (M'.emb x.2)))
          (a₂ := (c₁.map (M.emb x'.1), c₂.map (M'.emb x'.2))) he
        rw [Prod.mk.injEq] at h2
        have e1 := hM.1 (cmap_injOn c₁ (interior_subset (s := M.emb ⁻¹' c₁.dom) hx1)
          (interior_subset (s := M.emb ⁻¹' c₁.dom) hx1') h2.1)
        have e2 := hM'.1 (cmap_injOn c₂ (interior_subset (s := M'.emb ⁻¹' c₂.dom) hx2)
          (interior_subset (s := M'.emb ⁻¹' c₂.dom) hx2') h2.2)
        refine cinv_injOn c (hcube hy) (hcube hy') ?_
        rw [← hx, ← hx', Prod.ext e1 e2])
    rwa [chart_k hM c₁, chart_k hM' c₂] at h
  have hge : M.topDim + M'.topDim ≤ c.k := by
    obtain ⟨w, hw, hnhd⟩ := c.exists_nhd
    obtain ⟨x, hx⟩ : ∃ x, pe M M' x = w := hw
    set c₁ := chartAt hM x.1
    set c₂ := chartAt hM' x.2
    obtain ⟨Ω, hΩ, hwΩ, hsub⟩ := mem_nhdsWithin.1 hnhd
    have hopen : IsOpen (pe M M' ⁻¹' Ω) := hΩ.preimage (pe_isEmbedding hM hM').continuous
    obtain ⟨N₁, N₂, hN₁, hN₂, hxN₁, hxN₂, hNsub⟩ := isOpen_prod_iff.1
      (hopen.inter ((isOpen_interior (s := M.emb ⁻¹' c₁.dom)).prod
        (isOpen_interior (s := M'.emb ⁻¹' c₂.dom)))) x.1 x.2
      ⟨by rw [mem_preimage]; rw [show (x.1, x.2) = x from rfl, hx]; exact hwΩ,
        mem_interior_chartAt hM x.1, mem_interior_chartAt hM' x.2⟩
    obtain ⟨Ω₁, hΩ₁, hpre₁⟩ := (emb_isEmbedding hM).isInducing.isOpen_iff.1 hN₁
    obtain ⟨Ω₂, hΩ₂, hpre₂⟩ := (emb_isEmbedding hM').isInducing.isOpen_iff.1 hN₂
    have hdom₁ : M.emb x.1 ∈ c₁.dom :=
      interior_subset (s := M.emb ⁻¹' c₁.dom) (mem_interior_chartAt hM x.1)
    have hdom₂ : M'.emb x.2 ∈ c₂.dom :=
      interior_subset (s := M'.emb ⁻¹' c₂.dom) (mem_interior_chartAt hM' x.2)
    obtain ⟨O₁, hO₁, ne₁, hsub₁, hin₁⟩ := exists_open_cinv c₁ hdom₁ hΩ₁
      (by rw [← mem_preimage, hpre₁]; exact hxN₁)
    obtain ⟨O₂, hO₂, ne₂, hsub₂, hin₂⟩ := exists_open_cinv c₂ hdom₂ hΩ₂
      (by rw [← mem_preimage, hpre₂]; exact hxN₂)
    set s := splitE (rfl : c₁.k + c₂.k = c₁.k + c₂.k) with hs
    set O : Set (Euc (c₁.k + c₂.k)) := s ⁻¹' (O₁ ×ˢ O₂) with hOdef
    have hOo : IsOpen O := (hO₁.prod hO₂).preimage
      s.toLinearMap.continuous_of_finiteDimensional
    have hOne : O.Nonempty := by
      obtain ⟨u, hu⟩ := ne₁
      obtain ⟨v, hv⟩ := ne₂
      exact ⟨s.symm (u, v), by rw [hOdef, mem_preimage, s.apply_symm_apply]; exact ⟨hu, hv⟩⟩
    have hpt : ∀ w ∈ O, ∃ p : M.space × M'.space, M.emb p.1 = cinv c₁ (s w).1 ∧
        M'.emb p.2 = cinv c₂ (s w).2 ∧ pe M M' p ∈ c.dom := by
      intro w hw
      have hu := hsub₁ hw.1
      have hv := hsub₂ hw.2
      obtain ⟨p₁, hp₁⟩ : cinv c₁ (s w).1 ∈ M.carrier :=
        c₁.dom_subset (cinv_mem_dom c₁ (openCube_subset_cube _ hu))
      obtain ⟨p₂, hp₂⟩ : cinv c₂ (s w).2 ∈ M'.carrier :=
        c₂.dom_subset (cinv_mem_dom c₂ (openCube_subset_cube _ hv))
      have h1 : p₁ ∈ N₁ := by
        rw [← hpre₁, mem_preimage, hp₁]
        exact hin₁ _ hw.1
      have h2 : p₂ ∈ N₂ := by
        rw [← hpre₂, mem_preimage, hp₂]
        exact hin₂ _ hw.2
      have h3 := (hNsub (mk_mem_prod h1 h2)).1
      exact ⟨(p₁, p₂), hp₁, hp₂, hsub ⟨h3, mem_range_self (f := pe M M') (p₁, p₂)⟩⟩
    have hpe : ∀ w ∈ O, Fin.append (cinv c₁ (s w).1) (cinv c₂ (s w).2) ∈ c.dom := by
      intro w hw
      obtain ⟨p, h1, h2, h3⟩ := hpt w hw
      rw [← h1, ← h2]
      exact h3
    have pl1 : IsPLMap (Subtype.val : O → Euc (c₁.k + c₂.k)) (fun w => cinv c₁ (s w.1).1) := by
      have p : IsPLMap (Subtype.val : O → Euc (c₁.k + c₂.k)) (fun w => (s w.1).1) := by
        have id_pl : IsPLMap (Subtype.val : O → Euc (c₁.k + c₂.k))
            (fun w => (AffineMap.id ℝ _ : _ →ᵃ[ℝ] Euc (c₁.k + c₂.k)) w.1) := by
          have hbig : IsPLMap (Subtype.val : O → Euc (c₁.k + c₂.k)) (fun w => w.1) := by
            have hcu : O ⊆ cube (c₁.k + c₂.k) := by
              intro w hw
              have hu := openCube_subset_cube _ (hsub₁ hw.1)
              have hv := openCube_subset_cube _ (hsub₂ hw.2)
              constructor <;> intro i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i
              · exact hu.1 j
              · exact hv.1 j
              · exact hu.2 j
              · exact hv.2 j
            have hcp := isCompactPolyhedron_cube (c₁.k + c₂.k)
            exact pl_mono (f := fun w => w) hcu (PL.isPLMap_val hcp)
          exact hbig
        exact pl_affine id_pl ((LinearMap.fst ℝ _ _).comp s.toLinearMap).toAffineMap
      exact pl_comp (f := fun w => (s w).1) (g := cinv c₁) p (pl_cinv c₁)
        (fun w hw => openCube_subset_cube _ (hsub₁ hw.1))
    have pl2 : IsPLMap (Subtype.val : O → Euc (c₁.k + c₂.k)) (fun w => cinv c₂ (s w.1).2) := by
      have p : IsPLMap (Subtype.val : O → Euc (c₁.k + c₂.k)) (fun w => (s w.1).2) := by
        have hbig : IsPLMap (Subtype.val : O → Euc (c₁.k + c₂.k)) (fun w => w.1) := by
          have hcu : O ⊆ cube (c₁.k + c₂.k) := by
            intro w hw
            have hu := openCube_subset_cube _ (hsub₁ hw.1)
            have hv := openCube_subset_cube _ (hsub₂ hw.2)
            constructor <;> intro i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i
            · exact hu.1 j
            · exact hv.1 j
            · exact hu.2 j
            · exact hv.2 j
          have hcp := isCompactPolyhedron_cube (c₁.k + c₂.k)
          exact pl_mono (f := fun w => w) hcu (PL.isPLMap_val hcp)
        exact pl_affine hbig ((LinearMap.snd ℝ _ _).comp s.toLinearMap).toAffineMap
      exact pl_comp (f := fun w => (s w).2) (g := cinv c₂) p (pl_cinv c₂)
        (fun w hw => openCube_subset_cube _ (hsub₂ hw.2))
    refine le_trans (le_of_eq (by rw [chart_k hM c₁, chart_k hM' c₂])) (dim_le_of_pl_injOn hOo hOne
      (f := fun w => c.map (Fin.append (cinv c₁ (s w).1) (cinv c₂ (s w).2))) ?_ ?_)
    · exact pl_comp (f := fun w => Fin.append (cinv c₁ (s w).1) (cinv c₂ (s w).2)) (g := c.map)
        (pl_append pl1 pl2) (pl_cmap c) hpe
    · intro w hw w' hw' he
      have h1 := cmap_injOn c (hpe w hw) (hpe w' hw') he
      have h2 := (appendHomeo M.amb M'.amb).injective
        (a₁ := (cinv c₁ (s w).1, cinv c₂ (s w).2)) (a₂ := (cinv c₁ (s w').1, cinv c₂ (s w').2)) h1
      rw [Prod.mk.injEq] at h2
      have e1 := cinv_injOn c₁ (openCube_subset_cube _ (hsub₁ hw.1))
        (openCube_subset_cube _ (hsub₁ hw'.1)) h2.1
      have e2 := cinv_injOn c₂ (openCube_subset_cube _ (hsub₂ hw.2))
        (openCube_subset_cube _ (hsub₂ hw'.2)) h2.2
      exact s.injective (Prod.ext e1 e2)
  exact le_antisymm hle hge

/-! ### Germs of product coordinates -/

/-- An open piece of the open cube of `c` on which the passage to the product of `c₁` and `c₂`
is affine. -/
structure Germ (c : BallChart (M.prod M').carrier) where
  c₁ : BallChart M.carrier
  c₂ : BallChart M'.carrier
  h : c.k = c₁.k + c₂.k
  W : Set (Euc c.k)
  isOpen : IsOpen W
  nonempty : W.Nonempty
  sub : W ⊆ openCube c.k
  L : Euc c.k →ᵃ[ℝ] Euc c.k
  mem : ∀ y ∈ W, ∃ x : M.space × M'.space, pe M M' x = cinv c y ∧
    x.1 ∈ interior (M.emb ⁻¹' c₁.dom) ∧ x.2 ∈ interior (M'.emb ⁻¹' c₂.dom) ∧
    qmap c₁ c₂ h x = L y

namespace Germ

variable {c : BallChart (M.prod M').carrier}

/-- The sign which the germ assigns to `c`. -/
def val (G : Germ c) (ε₁ : Orientation M.carrier) (ε₂ : Orientation M'.carrier) : ℤˣ :=
  ε₁.sign G.c₁ * ε₂.sign G.c₂ * signOf (LinearMap.det G.L.linear)

theorem injOn (hM : M.IsPLCells) (hM' : M'.IsPLCells) (G : Germ c) : InjOn G.L G.W := by
  intro y hy y' hy' he
  obtain ⟨x, hx, hx1, hx2, hq⟩ := G.mem y hy
  obtain ⟨x', hx', hx1', hx2', hq'⟩ := G.mem y' hy'
  have := qmap_injective hM hM' G.c₁ G.c₂ G.h (interior_subset (s := M.emb ⁻¹' G.c₁.dom) hx1)
    (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) hx2)
    (interior_subset (s := M.emb ⁻¹' G.c₁.dom) hx1')
    (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) hx2') (by rw [hq, hq', he])
  refine cinv_injOn c (openCube_subset_cube _ (G.sub hy)) (openCube_subset_cube _ (G.sub hy')) ?_
  rw [← hx, ← hx', this]

theorem linear_injective (hM : M.IsPLCells) (hM' : M'.IsPLCells) (G : Germ c) :
    Function.Injective G.L.linear :=
  linear_injective_of_injOn G.isOpen G.nonempty (G.injOn hM hM')

theorem det_ne (hM : M.IsPLCells) (hM' : M'.IsPLCells) (G : Germ c) :
    LinearMap.det G.L.linear ≠ 0 :=
  (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo G.L.linear
    (G.linear_injective hM hM'))).ne_zero

end Germ

/-- On an open set lying over the two chart domains there is a germ. -/
theorem exists_piece (c : BallChart (M.prod M').carrier) (c₁ : BallChart M.carrier)
    (c₂ : BallChart M'.carrier) (h : c.k = c₁.k + c₂.k) {O : Set (Euc c.k)} (hO : IsOpen O)
    (hne : O.Nonempty) (hsub : O ⊆ openCube c.k) (hover : Over c c₁ c₂ O) :
    ∃ G : Germ c, G.c₁ = c₁ ∧ G.c₂ = c₂ ∧ G.W ⊆ O ∧ EqOn (Fq c c₁ c₂ h) G.L G.W := by
  obtain ⟨W, hW, hWne, hWO, L, hL⟩ := exists_affine_piece
    (pl_Fq c c₁ c₂ h (hsub.trans (openCube_subset_cube _)) hover) hO hne Subset.rfl
  refine ⟨⟨c₁, c₂, h, W, hW, hWne, hWO.trans hsub, L, fun y hy => ?_⟩, rfl, rfl, hWO, hL⟩
  obtain ⟨x, hx, hx1, hx2⟩ := hover y (hWO hy)
  exact ⟨x, hx, hx1, hx2, by rw [← Fq_eq_qmap c c₁ c₂ h hx, hL hy]⟩

theorem exists_germ (hM : M.IsPLCells) (hM' : M'.IsPLCells) (c : BallChart (M.prod M').carrier)
    {O : Set (Euc c.k)} (hO : IsOpen O) (hne : O.Nonempty) (hsub : O ⊆ openCube c.k) :
    ∃ G : Germ c, G.W ⊆ O := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx⟩ := exists_point c (openCube_subset_cube _ (hsub hy))
  set c₁ := chartAt hM x.1
  set c₂ := chartAt hM' x.2
  have h : c.k = c₁.k + c₂.k := by rw [prod_k hM hM' c, chart_k hM c₁, chart_k hM' c₂]
  obtain ⟨O', hO', hyO', hsub', hover⟩ := exists_over hM hM' c (hsub hy) c₁ c₂ x hx
    (mem_interior_chartAt hM x.1) (mem_interior_chartAt hM' x.2)
  obtain ⟨G, -, -, hG, -⟩ := exists_piece c c₁ c₂ h (hO.inter hO') ⟨y, hy, hyO'⟩
    (inter_subset_left.trans hsub) (fun z hz => hover z hz.2)
  exact ⟨G, hG.trans inter_subset_left⟩

/-- Two germs with overlapping domains assign the same sign. -/
theorem val_eq_of_inter (hM : M.IsPLCells) (hM' : M'.IsPLCells) (ε₁ : Orientation M.carrier)
    (ε₂ : Orientation M'.carrier) {c : BallChart (M.prod M').carrier} (G G' : Germ c)
    (hne : (G.W ∩ G'.W).Nonempty) : G'.val ε₁ ε₂ = G.val ε₁ ε₂ := by
  have hk₁ : G'.c₁.k = G.c₁.k := by rw [chart_k hM G'.c₁, chart_k hM G.c₁]
  have hk₂ : G'.c₂.k = G.c₂.k := by rw [chart_k hM' G'.c₂, chart_k hM' G.c₂]
  set W := G.W ∩ G'.W with hWdef
  have hWo : IsOpen W := G.isOpen.inter G'.isOpen
  have both : ∀ y ∈ W, ∃ x : M.space × M'.space, pe M M' x = cinv c y ∧
      x.1 ∈ interior (M.emb ⁻¹' G.c₁.dom) ∩ interior (M.emb ⁻¹' G'.c₁.dom) ∧
      x.2 ∈ interior (M'.emb ⁻¹' G.c₂.dom) ∩ interior (M'.emb ⁻¹' G'.c₂.dom) ∧
      qmap G.c₁ G.c₂ G.h x = G.L y ∧ qmap G'.c₁ G'.c₂ G'.h x = G'.L y := by
    intro y hy
    obtain ⟨x, hx, h1, h2, hq⟩ := G.mem y hy.1
    obtain ⟨x', hx', h1', h2', hq'⟩ := G'.mem y hy.2
    have : x' = x := pe_injective hM hM' (by rw [hx, hx'])
    subst this
    exact ⟨x', hx', ⟨h1, h1'⟩, ⟨h2, h2'⟩, hq, hq'⟩
  set E := affE G.L (G.linear_injective hM hM') with hE
  have hEL : ∀ y, E y = G.L y := affE_apply G.L _
  set Φ : Euc c.k →ᵃ[ℝ] Euc c.k := G'.L.comp E.symm.toAffineMap with hΦ
  have hΦE : ∀ y, Φ (G.L y) = G'.L y := fun y => by
    change G'.L (E.symm (G.L y)) = G'.L y
    rw [← hEL, E.symm_apply_apply]
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨x₀, hx₀, h1₀, h2₀, hq₀, -⟩ := both y₀ hy₀
  set s := splitE G.h with hs
  set s' := splitE G'.h with hs'
  have hS : IsOpen (E '' W) := isOpen_affE_image E hWo
  have hS' : IsOpen (s.symm ⁻¹' (E '' W)) :=
    hS.preimage s.symm.toLinearMap.continuous_of_finiteDimensional
  set u₀ := G.c₁.map (M.emb x₀.1) with hu₀
  set v₀ := G.c₂.map (M'.emb x₀.2) with hv₀
  have h00 : (u₀, v₀) ∈ s.symm ⁻¹' (E '' W) := by
    refine ⟨y₀, hy₀, ?_⟩
    rw [hEL, ← hq₀]
    rfl
  obtain ⟨O₁, O₂, hO₁, hO₂, hu, hv, hOsub⟩ := isOpen_prod_iff.1 hS' u₀ v₀ h00
  have pts : ∀ u ∈ O₁, ∀ v ∈ O₂, ∃ x : M.space × M'.space,
      x.1 ∈ interior (M.emb ⁻¹' G.c₁.dom) ∩ interior (M.emb ⁻¹' G'.c₁.dom) ∧
      x.2 ∈ interior (M'.emb ⁻¹' G.c₂.dom) ∩ interior (M'.emb ⁻¹' G'.c₂.dom) ∧
      G.c₁.map (M.emb x.1) = u ∧ G.c₂.map (M'.emb x.2) = v ∧
      s' (Φ (s.symm (u, v))) = (G'.c₁.map (M.emb x.1), G'.c₂.map (M'.emb x.2)) := by
    intro u hu' v hv'
    obtain ⟨y, hy, he⟩ := hOsub (mk_mem_prod hu' hv')
    obtain ⟨x, -, h1, h2, hq, hq'⟩ := both y hy
    rw [hEL] at he
    have h3 : (G.c₁.map (M.emb x.1), G.c₂.map (M'.emb x.2)) = (u, v) := by
      apply s.symm.injective
      rw [← he, ← hq]
      rfl
    rw [Prod.mk.injEq] at h3
    refine ⟨x, h1, h2, h3.1, h3.2, ?_⟩
    rw [← he, hΦE, ← hq']
    exact s'.apply_symm_apply _
  set Λ : (Euc G.c₁.k × Euc G.c₂.k) →ₗ[ℝ] (Euc G'.c₁.k × Euc G'.c₂.k) :=
    s'.toLinearMap ∘ₗ Φ.linear ∘ₗ s.symm.toLinearMap with hΛ
  have hΛsub : ∀ a b : Euc G.c₁.k × Euc G.c₂.k,
      s' (Φ (s.symm a)) - s' (Φ (s.symm b)) = Λ (a - b) := fun a b => by
    rw [← map_sub, affine_sub, ← map_sub]
    rfl
  set g₁ : Euc G.c₁.k →ₗ[ℝ] Euc G'.c₁.k :=
    LinearMap.fst ℝ _ _ ∘ₗ Λ ∘ₗ LinearMap.inl ℝ _ _ with hg₁
  set g₂ : Euc G.c₂.k →ₗ[ℝ] Euc G'.c₂.k :=
    LinearMap.snd ℝ _ _ ∘ₗ Λ ∘ₗ LinearMap.inr ℝ _ _ with hg₂
  have off₁ : LinearMap.snd ℝ _ _ ∘ₗ Λ ∘ₗ LinearMap.inl ℝ _ _ = 0 := by
    refine linear_eq_zero_of_open hO₁ hu _ fun u hu' => ?_
    obtain ⟨x, -, h2, -, e2, e3⟩ := pts u hu' v₀ hv
    obtain ⟨x', -, h2', -, e2', e3'⟩ := pts u₀ hu v₀ hv
    have hx2 : M'.emb x.2 = M'.emb x'.2 :=
      cmap_injOn G.c₂ (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) h2.1)
        (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) h2'.1) (by rw [e2, e2'])
    change (Λ (u - u₀, 0)).2 = 0
    have h := hΛsub (u, v₀) (u₀, v₀)
    rw [e3, e3'] at h
    simp only [Prod.mk_sub_mk, sub_self] at h
    rw [← h]
    change G'.c₂.map (M'.emb x.2) - G'.c₂.map (M'.emb x'.2) = 0
    rw [hx2, sub_self]
  have off₂ : LinearMap.fst ℝ _ _ ∘ₗ Λ ∘ₗ LinearMap.inr ℝ _ _ = 0 := by
    refine linear_eq_zero_of_open hO₂ hv _ fun v hv' => ?_
    obtain ⟨x, h1, -, e1, -, e3⟩ := pts u₀ hu v hv'
    obtain ⟨x', h1', -, e1', -, e3'⟩ := pts u₀ hu v₀ hv
    have hx1 : M.emb x.1 = M.emb x'.1 :=
      cmap_injOn G.c₁ (interior_subset (s := M.emb ⁻¹' G.c₁.dom) h1.1)
        (interior_subset (s := M.emb ⁻¹' G.c₁.dom) h1'.1) (by rw [e1, e1'])
    change (Λ (0, v - v₀)).1 = 0
    have h := hΛsub (u₀, v) (u₀, v₀)
    rw [e3, e3'] at h
    simp only [Prod.mk_sub_mk, sub_self] at h
    rw [← h]
    change G'.c₁.map (M.emb x.1) - G'.c₁.map (M.emb x'.1) = 0
    rw [hx1, sub_self]
  have hΛp : ∀ a b, Λ (a, b) = (g₁ a, g₂ b) := fun a b => by
    have e : ((a, b) : Euc G.c₁.k × Euc G.c₂.k) = (a, 0) + (0, b) := by simp
    have h1 : (Λ (a, 0)).2 = 0 := LinearMap.congr_fun off₁ a
    have h2 : (Λ (0, b)).1 = 0 := LinearMap.congr_fun off₂ b
    rw [e, map_add]
    ext1
    · change (Λ (a, 0)).1 + (Λ (0, b)).1 = g₁ a
      rw [h2, add_zero]
      rfl
    · change (Λ (a, 0)).2 + (Λ (0, b)).2 = g₂ b
      rw [h1, zero_add]
      rfl
  set g₁' : Euc G.c₁.k →ₗ[ℝ] Euc G.c₁.k := (castE hk₁).toLinearMap ∘ₗ g₁ with hg₁'
  set g₂' : Euc G.c₂.k →ₗ[ℝ] Euc G.c₂.k := (castE hk₂).toLinearMap ∘ₗ g₂ with hg₂'
  have hΦlin : Φ.linear = s.symm.toLinearMap ∘ₗ (g₁'.prodMap g₂') ∘ₗ s.symm.symm.toLinearMap := by
    refine LinearMap.ext fun w => ?_
    have h1 : Φ.linear w = s'.symm (Λ (s w)) := by
      change _ = s'.symm (s' (Φ.linear (s.symm (s w))))
      rw [s'.symm_apply_apply, s.symm_apply_apply]
    rw [h1, show s w = ((s w).1, (s w).2) from rfl, hΛp,
      splitE_symm_cast G.h G'.h hk₁ hk₂]
    rfl
  have hdetΦ : LinearMap.det Φ.linear = LinearMap.det g₁' * LinearMap.det g₂' := by
    rw [hΦlin, LinearMap.det_conj, det_prodMap_euc]
  have hcoh₁ : ε₁.sign G'.c₁ = ε₁.sign G.c₁ * signOf (LinearMap.det g₁') := by
    set N₁ : Set M.space := (interior (M.emb ⁻¹' G.c₁.dom) ∩ interior (M.emb ⁻¹' G'.c₁.dom)) ∩
      (fun p => G.c₁.map (M.emb p)) ⁻¹' O₁ with hN₁
    have hN₁o : IsOpen N₁ := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_interior.inter isOpen_interior) hO₁
      exact (continuousOn_cmap G.c₁).comp (emb_isEmbedding hM).continuous.continuousOn
        fun p hp => interior_subset (s := M.emb ⁻¹' G.c₁.dom) hp.1
    have hx₀N : x₀.1 ∈ N₁ := ⟨h1₀, hu⟩
    refine ε₁.coherent G.c₁ G'.c₁ hk₁.symm (M.emb x₀.1) (M.emb '' N₁) g₁' ⟨_, hx₀N, rfl⟩ ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨interior_subset (s := M.emb ⁻¹' G.c₁.dom) hp.1.1,
        interior_subset (s := M.emb ⁻¹' G'.c₁.dom) hp.1.2⟩
    · rw [mem_nhdsWithin_carrier hM, preimage_image_eq _ hM.1]
      exact hN₁o.mem_nhds hx₀N
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, h1, -, e1, -, e3⟩ := pts (G.c₁.map (M.emb p)) hp.2 v₀ hv
      obtain ⟨x', h1', -, e1', -, e3'⟩ := pts u₀ hu v₀ hv
      have hx : M.emb x.1 = M.emb p :=
        cmap_injOn G.c₁ (interior_subset (s := M.emb ⁻¹' G.c₁.dom) h1.1)
          (interior_subset (s := M.emb ⁻¹' G.c₁.dom) hp.1.1) e1
      have hx' : M.emb x'.1 = M.emb x₀.1 :=
        cmap_injOn G.c₁ (interior_subset (s := M.emb ⁻¹' G.c₁.dom) h1'.1)
          (interior_subset (s := M.emb ⁻¹' G.c₁.dom) h1₀.1) e1'
      have h := hΛsub (G.c₁.map (M.emb p), v₀) (u₀, v₀)
      rw [e3, e3'] at h
      simp only [Prod.mk_sub_mk, sub_self, hΛp, Prod.mk.injEq] at h
      have h' := congrArg (castE hk₁) h.1
      rw [hx, hx', map_sub] at h'
      exact h'.symm
  have hcoh₂ : ε₂.sign G'.c₂ = ε₂.sign G.c₂ * signOf (LinearMap.det g₂') := by
    set N₂ : Set M'.space := (interior (M'.emb ⁻¹' G.c₂.dom) ∩ interior (M'.emb ⁻¹' G'.c₂.dom)) ∩
      (fun p => G.c₂.map (M'.emb p)) ⁻¹' O₂ with hN₂
    have hN₂o : IsOpen N₂ := by
      refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_interior.inter isOpen_interior) hO₂
      exact (continuousOn_cmap G.c₂).comp (emb_isEmbedding hM').continuous.continuousOn
        fun p hp => interior_subset (s := M'.emb ⁻¹' G.c₂.dom) hp.1
    have hx₀N : x₀.2 ∈ N₂ := ⟨h2₀, hv⟩
    refine ε₂.coherent G.c₂ G'.c₂ hk₂.symm (M'.emb x₀.2) (M'.emb '' N₂) g₂' ⟨_, hx₀N, rfl⟩ ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨interior_subset (s := M'.emb ⁻¹' G.c₂.dom) hp.1.1,
        interior_subset (s := M'.emb ⁻¹' G'.c₂.dom) hp.1.2⟩
    · rw [mem_nhdsWithin_carrier hM', preimage_image_eq _ hM'.1]
      exact hN₂o.mem_nhds hx₀N
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨x, -, h2, -, e2, e3⟩ := pts u₀ hu (G.c₂.map (M'.emb p)) hp.2
      obtain ⟨x', -, h2', -, e2', e3'⟩ := pts u₀ hu v₀ hv
      have hx : M'.emb x.2 = M'.emb p :=
        cmap_injOn G.c₂ (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) h2.1)
          (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) hp.1.1) e2
      have hx' : M'.emb x'.2 = M'.emb x₀.2 :=
        cmap_injOn G.c₂ (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) h2'.1)
          (interior_subset (s := M'.emb ⁻¹' G.c₂.dom) h2₀.1) e2'
      have h := hΛsub (u₀, G.c₂.map (M'.emb p)) (u₀, v₀)
      rw [e3, e3'] at h
      simp only [Prod.mk_sub_mk, sub_self, hΛp, Prod.mk.injEq] at h
      have h' := congrArg (castE hk₂) h.2
      rw [hx, hx', map_sub] at h'
      exact h'.symm
  have hL' : G'.L = Φ.comp G.L := AffineMap.ext fun y => (hΦE y).symm
  have hdet : LinearMap.det G'.L.linear =
      LinearMap.det g₁' * LinearMap.det g₂' * LinearMap.det G.L.linear := by
    rw [hL', show (Φ.comp G.L).linear = Φ.linear ∘ₗ G.L.linear from rfl, LinearMap.det_comp, hdetΦ]
  have hne' := G'.det_ne hM hM'
  rw [hdet] at hne'
  have n12 := left_ne_zero_of_mul hne'
  unfold Germ.val
  rw [hcoh₁, hcoh₂, hdet, signOf_mul n12 (right_ne_zero_of_mul hne'),
    signOf_mul (left_ne_zero_of_mul n12) (right_ne_zero_of_mul n12)]
  apply Units.ext
  have h1 := congrArg Units.val (Int.units_mul_self (signOf (LinearMap.det g₁')))
  have h2 := congrArg Units.val (Int.units_mul_self (signOf (LinearMap.det g₂')))
  simp only [Units.val_mul, Units.val_one] at h1 h2 ⊢
  linear_combination ((ε₁.sign G.c₁ : ℤ) * (ε₂.sign G.c₂ : ℤ) *
      (signOf (LinearMap.det G.L.linear) : ℤ) *
      ((signOf (LinearMap.det g₂') : ℤ) * (signOf (LinearMap.det g₂') : ℤ))) * h1 +
    ((ε₁.sign G.c₁ : ℤ) * (ε₂.sign G.c₂ : ℤ) * (signOf (LinearMap.det G.L.linear) : ℤ)) * h2

/-! ### Constancy of the sign over the cube -/

theorem val_local (hM : M.IsPLCells) (hM' : M'.IsPLCells) (ε₁ : Orientation M.carrier)
    (ε₂ : Orientation M'.carrier) (c : BallChart (M.prod M').carrier) {y : Euc c.k}
    (hy : y ∈ openCube c.k) :
    ∃ r > 0, ball y r ⊆ openCube c.k ∧
      ∃ v : ℤˣ, ∀ G : Germ c, (G.W ∩ ball y r).Nonempty → G.val ε₁ ε₂ = v := by
  obtain ⟨x, hx⟩ := exists_point c (openCube_subset_cube _ hy)
  set c₁ := chartAt hM x.1
  set c₂ := chartAt hM' x.2
  have h : c.k = c₁.k + c₂.k := by rw [prod_k hM hM' c, chart_k hM c₁, chart_k hM' c₂]
  obtain ⟨O, hO, hyO, hsub, hover⟩ := exists_over hM hM' c hy c₁ c₂ x hx
    (mem_interior_chartAt hM x.1) (mem_interior_chartAt hM' x.2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO y hyO
  have hBc := (hball.trans hsub).trans (openCube_subset_cube _)
  have hoverB : Over c c₁ c₂ (ball y r) := fun z hz => hover z (hball hz)
  have hpl : IsPLMap (Subtype.val : ball y r → Euc c.k)
      (fun w => consOne c.k (Fq c c₁ c₂ h w.1)) :=
    pl_affine (pl_Fq c c₁ c₂ h hBc hoverB) (consOne c.k)
  have hinj := Fq_injOn hM hM' c c₁ c₂ h hBc hoverB
  obtain ⟨σ, hσ⟩ := MFWellPosed.Sign.proved c.k (ball y r) isOpen_ball
    (convex_ball y r).isPreconnected 0 (fun w => consOne c.k (Fq c c₁ c₂ h w)) hpl
    (fun w _ h0 => by
      have := congrFun h0 0
      change (1 : ℝ) = 0 at this
      exact one_ne_zero this)
    (fun w hw w' hw' t t' ht ht' he => by
      have h0 := congrFun he 0
      change t * ((1 : ℝ) - 0) = t' * ((1 : ℝ) - 0) at h0
      have htt : t = t' := by simpa using h0
      rw [← htt] at he
      have h1 := smul_right_injective _ ht.ne' he
      rw [sub_zero, sub_zero] at h1
      refine hinj hw hw' (funext fun i => ?_)
      exact congrFun h1 i.succ)
  refine ⟨r, hr, hball.trans hsub, ε₁.sign c₁ * ε₂.sign c₂ * σ, fun G hG => ?_⟩
  obtain ⟨H, hH1, hH2, hHW, hHL⟩ := exists_piece c c₁ c₂ h (G.isOpen.inter isOpen_ball) hG
    (inter_subset_right.trans (hball.trans hsub)) (fun z hz => hover z (hball hz.2))
  obtain ⟨w, hw⟩ := H.nonempty
  have hsgn := (hσ H.W ((consOne c.k).comp H.L) H.isOpen (hHW.trans inter_subset_right)
    (fun z hz => by
      change consOne c.k (Fq c c₁ c₂ h z) = consOne c.k (H.L z)
      rw [hHL hz]) w hw).2
  rw [sub_zero] at hsgn
  change signOf (LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (c.k + 1) => ℝ)
      0).smulRight (Fin.cons 1 (H.L w) : Euc (c.k + 1)) +
    ((consOne c.k).linear.comp H.L.linear).comp (LinearMap.funLeft ℝ ℝ Fin.succ))) = σ at hsgn
  rw [det_cone] at hsgn
  have hHv : H.val ε₁ ε₂ = ε₁.sign c₁ * ε₂.sign c₂ * σ := by
    unfold Germ.val
    rw [hH1, hH2, hsgn]
  have hmeet : (H.W ∩ G.W).Nonempty := ⟨w, hw, (hHW hw).1⟩
  rw [val_eq_of_inter hM hM' ε₁ ε₂ H G hmeet, hHv]

theorem val_const (hM : M.IsPLCells) (hM' : M'.IsPLCells) (ε₁ : Orientation M.carrier)
    (ε₂ : Orientation M'.carrier) {c : BallChart (M.prod M').carrier} (G G' : Germ c) :
    G.val ε₁ ε₂ = G'.val ε₁ ε₂ := by
  have loc := fun y : openCube c.k => val_local hM hM' ε₁ ε₂ c y.2
  choose r hr hball v hv using loc
  have step : ∀ y y' : openCube c.k, (ball y.1 (r y) ∩ ball y'.1 (r y')).Nonempty →
      v y = v y' := by
    intro y y' hne
    obtain ⟨H, hH⟩ := exists_germ hM hM' c (isOpen_ball.inter isOpen_ball) hne
      (inter_subset_left.trans (hball y))
    obtain ⟨w, hw⟩ := H.nonempty
    rw [← hv y H ⟨w, hw, (hH hw).1⟩, ← hv y' H ⟨w, hw, (hH hw).2⟩]
  have hlc : IsLocallyConstant v := by
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    exact ⟨Subtype.val ⁻¹' ball y.1 (r y), isOpen_ball.preimage continuous_subtype_val,
      mem_ball_self (hr y), fun y' hy' => step y' y ⟨y'.1, mem_ball_self (hr y'), hy'⟩⟩
  have : PreconnectedSpace (openCube c.k) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_openCube c.k).isPreconnected
  have all : ∀ y y' : openCube c.k, v y = v y' := fun y y' =>
    hlc.apply_eq_of_preconnectedSpace y y'
  obtain ⟨y, hy⟩ := G.nonempty
  obtain ⟨y', hy'⟩ := G'.nonempty
  rw [hv ⟨y, G.sub hy⟩ G ⟨y, hy, mem_ball_self (hr _)⟩,
    hv ⟨y', G'.sub hy'⟩ G' ⟨y', hy', mem_ball_self (hr _)⟩]
  exact all _ _

end Prod

theorem orientation_ext {N : ℕ} {A : Set (Euc N)} {o o' : Orientation A}
    (h : ∀ c, o.sign c = o'.sign c) : o = o' := by
  cases o
  cases o'
  congr
  exact funext h

/-! ### The theorem -/

theorem proved : ProductOrientationWellPosed := by
  intro M M' hM hM' ε₁ ε₂
  have hex : ∀ c : BallChart (M.prod M').carrier, ∃ G : Germ c, G.W ⊆ openCube c.k := fun c =>
    exists_germ hM hM' c (isOpen_openCube _) ⟨_, half_mem_openCube _⟩ Subset.rfl
  choose G _ using hex
  set σ : BallChart (M.prod M').carrier → ℤˣ := fun c => (G c).val ε₁ ε₂ with hσdef
  have hσ : ∀ c (H : Germ c), H.val ε₁ ε₂ = σ c := fun c H => val_const hM hM' ε₁ ε₂ H (G c)
  have htop : PLCellsData.topology (M.prod M') = instTopologicalSpaceProd :=
    (pe_isEmbedding hM hM').isInducing.eq_induced.symm
  have hcoh : IsCoherentSign σ := by
    intro c c' h z U g hz hU hnhd hg
    obtain ⟨Ω, hΩ, hzΩ, hsub⟩ := mem_nhdsWithin.1 hnhd
    obtain ⟨O, hO, hOne, hOc, hOΩ⟩ := exists_open_cinv c (hU hz).1 hΩ hzΩ
    obtain ⟨H, hH⟩ := exists_germ hM hM' c hO hOne hOc
    have hmemU : ∀ y ∈ H.W, cinv c y ∈ U := fun y hy =>
      hsub ⟨hOΩ y (hH hy), c.dom_subset (cinv_mem_dom c (openCube_subset_cube _ (H.sub hy)))⟩
    set Ψ : Euc c.k →ᵃ[ℝ] Euc c.k :=
      AffineMap.const ℝ (Euc c.k) (castVec h.symm (c'.map z) - g (c.map z)) + g.toAffineMap
      with hΨdef
    have hΨlin : Ψ.linear = g := by
      refine LinearMap.ext fun w => ?_
      change 0 + g w = g w
      rw [zero_add]
    have hΨ : ∀ y ∈ H.W, castVec h.symm (c'.map (cinv c y)) = Ψ y := by
      intro y hy
      have h1 := hg _ (hmemU y hy)
      rw [cmap_cinv c (openCube_subset_cube _ (H.sub hy)), map_sub] at h1
      change _ = (castVec h.symm (c'.map z) - g (c.map z)) + g y
      rw [sub_add_eq_add_sub, add_comm, ← sub_add_eq_add_sub, h1, sub_add_cancel]
    have hΨinj : InjOn Ψ H.W := by
      intro y hy y' hy' e
      rw [← hΨ y hy, ← hΨ y' hy'] at e
      have e' := (castE h.symm).injective e
      have := cmap_injOn c' (hU (hmemU y hy)).2 (hU (hmemU y' hy')).2 e'
      exact cinv_injOn c (openCube_subset_cube _ (H.sub hy)) (openCube_subset_cube _ (H.sub hy'))
        this
    have hgi : Function.Injective Ψ.linear := linear_injective_of_injOn H.isOpen H.nonempty hΨinj
    set F := affE Ψ hgi with hF
    have hFΨ : ∀ y, F y = Ψ y := affE_apply Ψ hgi
    set e := castE h with he
    set W' : Set (Euc c'.k) := e '' (F '' H.W) with hW'
    have hW'o : IsOpen W' :=
      e.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ (isOpen_affE_image F H.isOpen)
    have hpt : ∀ y ∈ H.W, e (F y) = c'.map (cinv c y) := by
      intro y hy
      rw [hFΨ, ← hΨ y hy]
      funext i
      rfl
    have hW'c : W' ⊆ openCube c'.k := by
      refine open_subset_openCube hW'o ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hpt y hy]
      exact cmap_mem_cube c' (hU (hmemU y hy)).2
    set L' : Euc c'.k →ᵃ[ℝ] Euc c'.k := e.toLinearMap.toAffineMap.comp
      (H.L.comp (F.symm.toAffineMap.comp e.symm.toLinearMap.toAffineMap)) with hL'
    have h' : c'.k = H.c₁.k + H.c₂.k := h ▸ H.h
    have hH' : ∀ y'' ∈ W', ∃ x : M.space × M'.space, pe M M' x = cinv c' y'' ∧
        x.1 ∈ interior (M.emb ⁻¹' H.c₁.dom) ∧ x.2 ∈ interior (M'.emb ⁻¹' H.c₂.dom) ∧
        qmap H.c₁ H.c₂ h' x = L' y'' := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨x, hx, hx1, hx2, hq⟩ := H.mem y hy
      refine ⟨x, ?_, hx1, hx2, ?_⟩
      · rw [hx, hpt y hy, cinv_cmap c' (hU (hmemU y hy)).2]
      · have h1 : L' (e (F y)) = e (H.L y) := by
          change e (H.L (F.symm (e.symm (e (F y))))) = _
          rw [e.symm_apply_apply, F.symm_apply_apply]
        rw [h1, ← hq]
        funext i
        rfl
    set H' : Germ c' := ⟨H.c₁, H.c₂, h', W', hW'o, (H.nonempty.image _).image _, hW'c, L', hH'⟩
      with hH'def
    have hinv : F.symm.toAffineMap.linear ∘ₗ g = LinearMap.id := by
      have : F.symm.toAffineMap.comp Ψ = AffineMap.id ℝ (Euc c.k) := AffineMap.ext fun y => by
        change F.symm (Ψ y) = y
        rw [← hFΨ, F.symm_apply_apply]
      have h1 := congrArg AffineMap.linear this
      rw [← hΨlin]
      exact h1
    have hgd : LinearMap.det g ≠ 0 := by
      intro h0
      have := congrArg LinearMap.det hinv
      rw [LinearMap.det_comp, h0, mul_zero, LinearMap.det_id] at this
      exact zero_ne_one this
    have hFd : LinearMap.det F.symm.toAffineMap.linear = (LinearMap.det g)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← LinearMap.det_comp, hinv, LinearMap.det_id]
    have hdet : LinearMap.det L'.linear = LinearMap.det H.L.linear * (LinearMap.det g)⁻¹ := by
      have : L'.linear = e.toLinearMap ∘ₗ (H.L.linear ∘ₗ F.symm.toAffineMap.linear) ∘ₗ
          e.symm.toLinearMap := rfl
      rw [this, LinearMap.det_conj, LinearMap.det_comp, hFd]
    have hHd := H.det_ne hM hM'
    have hval : H'.val ε₁ ε₂ = H.val ε₁ ε₂ * signOf (LinearMap.det g) := by
      unfold Germ.val
      change ε₁.sign H.c₁ * ε₂.sign H.c₂ * signOf (LinearMap.det L'.linear) = _
      rw [hdet, signOf_mul hHd (inv_ne_zero hgd), signOf_inv, ← mul_assoc]
    rw [← hσ c' H', ← hσ c H, hval]
  refine ⟨⟨σ, hcoh⟩, ?_, ?_⟩
  · intro c₁ c₂ c h z U g hz hU hdom hg
    have hU' : U ∈ @nhds (M.space × M'.space) instTopologicalSpaceProd z := hU
    obtain ⟨U', hU'sub, hU'o, hzU'⟩ := mem_nhds_iff.1 hU'
    obtain ⟨Ω, hΩ, hpre⟩ := (pe_isEmbedding hM hM').isInducing.isOpen_iff.1 hU'o
    have hzc : pe M M' z ∈ c.dom := (hdom z (hU'sub hzU')).2.2
    have hzΩ : pe M M' z ∈ Ω := by
      rw [← mem_preimage, hpre]
      exact hzU'
    obtain ⟨O, hO, hOne, hOc, hOΩ⟩ := exists_open_cinv c hzc hΩ hzΩ
    have pts : ∀ y ∈ O, ∃ x ∈ U', pe M M' x = cinv c y ∧ c.map (pe M M' x) = y := by
      intro y hy
      obtain ⟨x, hx⟩ := exists_point c (openCube_subset_cube _ (hOc hy))
      refine ⟨x, ?_, hx, by rw [hx, cmap_cinv c (openCube_subset_cube _ (hOc hy))]⟩
      rw [← hpre, mem_preimage, hx]
      exact hOΩ y hy
    have hgx : ∀ x ∈ U', g (qmap c₁ c₂ h x - qmap c₁ c₂ h z) =
        c.map (pe M M' x) - c.map (pe M M' z) := fun x hx => hg x (hU'sub hx)
    have hgs : Function.Surjective g := by
      obtain ⟨a, ha⟩ := hOne
      refine surjective_of_open_image g hO ha (b := c.map (pe M M' z)) fun y hy => ?_
      obtain ⟨x, hxU, -, hxy⟩ := pts y hy
      exact ⟨_, by rw [hgx x hxU, hxy]⟩
    set gE := LinearEquiv.ofInjectiveEndo g (LinearMap.injective_iff_surjective.2 hgs) with hgE
    set L : Euc c.k →ᵃ[ℝ] Euc c.k := AffineMap.const ℝ (Euc c.k)
      (qmap c₁ c₂ h z - gE.symm (c.map (pe M M' z))) + gE.symm.toLinearMap.toAffineMap with hL
    have hLlin : L.linear = gE.symm.toLinearMap := by
      refine LinearMap.ext fun w => ?_
      change 0 + gE.symm w = gE.symm w
      rw [zero_add]
    have hmem : ∀ y ∈ O, ∃ x : M.space × M'.space, pe M M' x = cinv c y ∧
        x.1 ∈ interior (M.emb ⁻¹' c₁.dom) ∧ x.2 ∈ interior (M'.emb ⁻¹' c₂.dom) ∧
        qmap c₁ c₂ h x = L y := by
      intro y hy
      obtain ⟨x, hxU, hx, hxy⟩ := pts y hy
      have h1 : Prod.fst '' U' ⊆ M.emb ⁻¹' c₁.dom := by
        rintro _ ⟨w, hw, rfl⟩
        exact (hdom w (hU'sub hw)).1
      have h2 : Prod.snd '' U' ⊆ M'.emb ⁻¹' c₂.dom := by
        rintro _ ⟨w, hw, rfl⟩
        exact (hdom w (hU'sub hw)).2.1
      refine ⟨x, hx, interior_maximal h1 (isOpenMap_fst _ hU'o) ⟨x, hxU, rfl⟩,
        interior_maximal h2 (isOpenMap_snd _ hU'o) ⟨x, hxU, rfl⟩, ?_⟩
      have h3 := hgx x hxU
      rw [hxy] at h3
      have h4 : qmap c₁ c₂ h x - qmap c₁ c₂ h z = gE.symm (y - c.map (pe M M' z)) := by
        rw [← h3]
        exact (gE.symm_apply_apply _).symm
      change _ = (qmap c₁ c₂ h z - gE.symm (c.map (pe M M' z))) + gE.symm y
      rw [sub_eq_iff_eq_add] at h4
      rw [h4, map_sub]
      abel
    set H : Germ c := ⟨c₁, c₂, h, O, hO, hOne, hOc, L, hmem⟩ with hH
    change σ c = _
    rw [← hσ c H]
    unfold Germ.val
    change ε₁.sign c₁ * ε₂.sign c₂ * signOf (LinearMap.det L.linear) = _
    have hd : LinearMap.det L.linear = (LinearMap.det g)⁻¹ := by
      rw [hLlin]
      exact LinearEquiv.det_coe_symm gE
    rw [hd, signOf_inv]
  · intro ε' hε'
    refine orientation_ext fun c => ?_
    set H := G c with hH
    change ε'.sign c = (G c).val ε₁ ε₂
    rw [← hH]
    have hinj := H.linear_injective hM hM'
    set gE := LinearEquiv.ofInjectiveEndo H.L.linear hinj with hgE
    set V : Set (M.space × M'.space) := interior (M.emb ⁻¹' H.c₁.dom) ×ˢ
      interior (M'.emb ⁻¹' H.c₂.dom) with hV
    set U : Set (M.space × M'.space) := V ∩ qmap H.c₁ H.c₂ H.h ⁻¹' (H.L '' H.W) with hU
    have hVo : IsOpen V := isOpen_interior.prod isOpen_interior
    have hqc : ContinuousOn (qmap H.c₁ H.c₂ H.h) V := by
      refine (splitE H.h).symm.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn ?_
      refine ContinuousOn.prod ?_ ?_
      · exact (continuousOn_cmap H.c₁).comp
          ((emb_isEmbedding hM).continuous.comp continuous_fst).continuousOn
          fun p hp => interior_subset (s := M.emb ⁻¹' H.c₁.dom) hp.1
      · exact (continuousOn_cmap H.c₂).comp
          ((emb_isEmbedding hM').continuous.comp continuous_snd).continuousOn
          fun p hp => interior_subset (s := M'.emb ⁻¹' H.c₂.dom) hp.2
    have hLo : IsOpen (H.L '' H.W) := by
      have : H.L '' H.W = affE H.L hinj '' H.W :=
        image_congr fun y _ => (affE_apply H.L hinj y).symm
      rw [this]
      exact isOpen_affE_image _ H.isOpen
    have hUo : IsOpen U := hqc.isOpen_inter_preimage hVo hLo
    have hpt : ∀ x ∈ U, ∃ y ∈ H.W, H.L y = qmap H.c₁ H.c₂ H.h x ∧ pe M M' x = cinv c y ∧
        c.map (pe M M' x) = y := by
      intro x hx
      obtain ⟨y, hy, he⟩ := hx.2
      obtain ⟨x', hx', h1, h2, hq⟩ := H.mem y hy
      have : x = x' := qmap_injective hM hM' H.c₁ H.c₂ H.h
        (interior_subset (s := M.emb ⁻¹' H.c₁.dom) hx.1.1)
        (interior_subset (s := M'.emb ⁻¹' H.c₂.dom) hx.1.2)
        (interior_subset (s := M.emb ⁻¹' H.c₁.dom) h1)
        (interior_subset (s := M'.emb ⁻¹' H.c₂.dom) h2) (by rw [hq, he])
      subst this
      exact ⟨y, hy, he, hx', by rw [hx', cmap_cinv c (openCube_subset_cube _ (H.sub hy))]⟩
    obtain ⟨y₀, hy₀⟩ := H.nonempty
    obtain ⟨x₀, hx₀, h1, h2, hq₀⟩ := H.mem y₀ hy₀
    have hx₀U : x₀ ∈ U := ⟨⟨h1, h2⟩, y₀, hy₀, hq₀.symm⟩
    have hnhds : U ∈ @nhds (M.prod M').space (PLCellsData.topology (M.prod M')) x₀ := by
      rw [htop]
      exact hUo.mem_nhds hx₀U
    have key := hε' H.c₁ H.c₂ c H.h x₀ U gE.symm.toLinearMap hx₀U (by rw [← htop]; exact hnhds) (fun x hx => by
      refine ⟨interior_subset (s := M.emb ⁻¹' H.c₁.dom) hx.1.1,
        interior_subset (s := M'.emb ⁻¹' H.c₂.dom) hx.1.2, ?_⟩
      obtain ⟨y, hy, -, he, -⟩ := hpt x hx
      change pe M M' x ∈ c.dom
      rw [he]
      exact cinv_mem_dom c (openCube_subset_cube _ (H.sub hy))) (fun x hx => by
      obtain ⟨y, -, he, -, hc⟩ := hpt x hx
      obtain ⟨y', hy', he', -, hc'⟩ := hpt x₀ hx₀U
      change gE.symm (qmap H.c₁ H.c₂ H.h x - qmap H.c₁ H.c₂ H.h x₀) =
        c.map (pe M M' x) - c.map (pe M M' x₀)
      rw [← he, ← he', hc, hc', affine_sub]
      exact gE.symm_apply_apply _)
    rw [key]
    unfold Germ.val
    rw [LinearEquiv.det_coe_symm, signOf_inv]
    rfl

end ImplicitAtlas.Full.EQ.MFWellPosed.Product

end
