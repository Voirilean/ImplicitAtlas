import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductFace
import ImplicitAtlas.Impl.Full.EQ.MFProductOrient.Core

/-!
# Codimension-one faces of products and their orientations

A face of codimension one of `M × M'` is a face of codimension one of one factor times the whole
other factor.  The orientation induced on it by the product orientation is the product
orientation, up to the sign `(-1)^(dim M)` on the faces `M × ∂M'`.
-/

noncomputable section

open Set Filter Topology Metric

namespace ImplicitAtlas.Full.EQ.MFProductOrient

open ImplicitAtlas.Full.EQ.MFWellPosed.Product
open ImplicitAtlas.Full.EQ.MFWellPosed.Face
open ImplicitAtlas.Full.EQ.MFChainOps
open Classical

/-! ### Dimensions of faces -/

theorem castVec_mem_cube {a b : ℕ} (h : a = b) {v : Euc a} (hv : v ∈ cube a) :
    castVec h v ∈ cube b := by
  subst h
  exact hv

/-- A face has at most the dimension of the manifold, with equality only for the top face. -/
theorem dim_le_and_eq {M : PLCellsData} (hM : M.IsPLCells) (s : M.S) :
    M.dim s ≤ M.topDim ∧ (M.dim s = M.topDim → s = M.top) := by
  have htop : ∀ t, t ≤ M.top := hM.2.2.2.1
  obtain ⟨hconn, -, hpl, -⟩ := hM.2.2.2.2 s
  set A := M.emb '' M.closedFace s with hA
  have hAc : A ⊆ M.carrier := image_subset_range _ _
  obtain ⟨p, hp⟩ := hconn.nonempty
  set c := manifoldChart hpl p hp with hc
  have hck : c.k = M.dim s := chart_dim hpl c
  have hpdom : p ∈ c.dom := mem_of_mem_nhdsWithin hp (manifoldChart_nhd hpl p hp)
  obtain ⟨p', hp'⟩ := hAc hp
  set d := chartAt hM p' with hd
  have hdnhd : d.dom ∈ 𝓝[M.carrier] p := by
    rw [← hp']
    exact (mem_nhdsWithin_carrier hM _ _).2
      (mem_interior_iff_mem_nhds.1 (mem_interior_chartAt hM _))
  have hdk : d.k = M.topDim := chart_k hM d
  obtain ⟨Ω, hΩ, hpΩ, hsub⟩ := mem_nhdsWithin.1 hdnhd
  obtain ⟨W, hW, hWne, hWo, hWΩ⟩ := exists_open_cinv c hpdom hΩ hpΩ
  have hcube : W ⊆ cube c.k := hWo.trans (openCube_subset_cube _)
  have hmem : ∀ u ∈ W, cinv c u ∈ d.dom := fun u hu =>
    hsub ⟨hWΩ u hu, hAc (c.dom_subset (cinv_mem_dom c (hcube hu)))⟩
  have hpl' : IsPLMap (Subtype.val : W → Euc c.k) (fun u => d.map (cinv c u.1)) :=
    pl_comp (f := cinv c) (g := d.map) (pl_mono hcube (pl_cinv c)) (pl_cmap d) hmem
  have hinj : InjOn (fun u => d.map (cinv c u)) W := fun u hu u' hu' h =>
    cinv_injOn c (hcube hu) (hcube hu') (cmap_injOn d (hmem u hu) (hmem u' hu') h)
  have hle : c.k ≤ d.k := dim_le_of_pl_injOn hW hWne (f := fun u => d.map (cinv c u)) hpl' hinj
  refine ⟨by omega, fun heq => ?_⟩
  have he : c.k = d.k := by omega
  set f : Euc c.k → Euc c.k := fun u => castVec he.symm (d.map (cinv c u)) with hf
  have hplf : IsPLMap (Subtype.val : W → Euc c.k) (fun u => f u.1) :=
    pl_affine hpl' (castE he.symm).toLinearMap.toAffineMap
  obtain ⟨W', hW', hW'ne, hW'W, L, hL⟩ := exists_affine_piece hplf hW hWne Subset.rfl
  have hLinj : Function.Injective L.linear := by
    refine linear_injective_of_injOn hW' hW'ne fun u hu v hv h => ?_
    rw [← hL hu, ← hL hv] at h
    exact hinj (hW'W hu) (hW'W hv) ((castE he.symm).injective h)
  have hLo : IsOpen (L '' W') := by
    have : L '' W' = affE L hLinj '' W' := image_congr fun w _ => (affE_apply L hLinj w).symm
    rw [this]
    exact isOpen_affE_image _ hW'
  have hLc : L '' W' ⊆ openCube c.k := by
    refine open_subset_openCube hLo ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [← hL hu]
    exact castVec_mem_cube _ (cmap_mem_cube d (hmem u (hW'W hu)))
  obtain ⟨u₀, hu₀⟩ := hW'ne
  set x := cinv c u₀ with hx
  have hxA : x ∈ A := c.dom_subset (cinv_mem_dom c (hcube (hW'W hu₀)))
  obtain ⟨x', hx'⟩ := hAc hxA
  have hxd : d.dom ∈ 𝓝[M.carrier] x := mem_nhdsWithin.2 ⟨Ω, hΩ, hWΩ u₀ (hW'W hu₀), hsub⟩
  have hint : IsPLInteriorPoint M.topDim M.carrier x := by
    have h1 : IsPLInteriorPoint c.k M.carrier x := by
      refine interior_of_chart d he.symm hxd (hmem u₀ (hW'W hu₀)) ?_
      have e : cc d he.symm x = L u₀ := hL hu₀
      rw [e]
      exact hLc (mem_image_of_mem _ hu₀)
    have e : c.k = M.topDim := by omega
    rwa [e] at h1
  have htopA : M.emb '' M.closedFace M.top = M.carrier := by
    have : M.closedFace M.top = univ := eq_univ_of_forall fun y => htop _
    rw [this, image_univ]
    rfl
  have h2 : M.strat x' = M.top := by
    refine ((hM.2.2.2.2 M.top).2.2.2 x').1 ⟨htop _, ?_⟩
    rw [htopA, hx']
    exact hint
  have h3 : x' ∈ M.closedFace s := by
    obtain ⟨y, hy, hyx⟩ := hxA
    have : y = x' := hM.1 (hyx.trans hx'.symm)
    exact this ▸ hy
  have h4 : M.strat x' ≤ s := h3
  rw [h2] at h4
  exact le_antisymm (htop s) h4

theorem productFaceDim : ProductFaceDim := by
  intro I I' Y Y' i i' s s' h
  obtain ⟨h1, h2⟩ := dim_le_and_eq (Y.valid.1 i) s
  obtain ⟨h1', h2'⟩ := dim_le_and_eq (Y'.valid.1 i') s'
  by_cases hs : (Y.toFaceIndex.obj i).dim s = (Y.toFaceIndex.obj i).topDim
  · exact Or.inr ⟨h2 hs, by omega⟩
  · by_cases hs' : (Y'.toFaceIndex.obj i').dim s' = (Y'.toFaceIndex.obj i').topDim
    · exact Or.inl ⟨by omega, h2' hs'⟩
    · omega

/-! ### The data of a face -/

/-- A codimension-one face of a member of an MF-set, as face data. -/
def faceSetup {I : Type} (Y : MFSet I) (i : I) (s : Y.toFaceIndex.face i)
    (hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
      (Y.toFaceIndex.obj i).topDim) : Setup where
  M := Y.toFaceIndex.obj i
  M' := Y.toFaceIndex.obj (Y.toFaceIndex.child i s)
  incl := Y.toFaceIndex.incl i s
  hM := Y.valid.1 i
  hM' := Y.valid.1 (Y.toFaceIndex.child i s)
  inj := (Y.valid.2 i s).1
  pl := by
    obtain ⟨-, -, -, -, -, hpl, -⟩ := Y.valid.2 i s
    exact hpl
  bdry := by
    intro x hint
    have hM := Y.valid.1 i
    have hM' := Y.valid.1 (Y.toFaceIndex.child i s)
    obtain ⟨-, -, ⟨e, he⟩, hstrat, hdimσ, -, -⟩ := Y.valid.2 i s
    have hs : s ≠ (Y.toFaceIndex.obj i).top := by
      intro hs
      have h1 : (e (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).top :
          (Y.toFaceIndex.obj i).S) = s := by
        refine le_antisymm (e (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).top).2 ?_
        have h2 := e.monotone (hM'.2.2.2.1 (e.symm ⟨s, le_rfl⟩))
        rw [e.apply_symm_apply] at h2
        exact h2
      have h3 := hdimσ (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).top
      rw [← he, h1] at h3
      have h4 := congrArg (Y.toFaceIndex.obj i).dim hs
      unfold PLCellsData.topDim at hdim
      omega
    have htop : (Y.toFaceIndex.obj i).strat (Y.toFaceIndex.incl i s x) =
        (Y.toFaceIndex.obj i).top := by
      have h := ((hM.2.2.2.2 (Y.toFaceIndex.obj i).top).2.2.2 (Y.toFaceIndex.incl i s x)).1
      have e1 : (Y.toFaceIndex.obj i).closedFace (Y.toFaceIndex.obj i).top = univ :=
        eq_univ_of_forall fun x => hM.2.2.2.1 _
      rw [e1, image_univ] at h
      exact h ⟨mem_univ _, hint⟩
    have hle : (Y.toFaceIndex.obj i).strat (Y.toFaceIndex.incl i s x) ≤ s := by
      rw [hstrat, ← he]
      exact (e _).2
    rw [htop] at hle
    exact hs (le_antisymm (hM.2.2.2.1 s) hle)
  hdim := hdim

/-- Near any point of a face there is an open set of points described by one germ. -/
theorem exists_face_open (S : Setup) (c₃ : BallChart S.M'.carrier) {V : Set S.M'.space}
    (hV : IsOpen V) {x : S.M'.space} (hxV : x ∈ V)
    (hx : x ∈ interior (S.M'.emb ⁻¹' c₃.dom)) :
    ∃ (G : S.FGerm c₃) (O : Set S.M'.space), IsOpen O ∧ O.Nonempty ∧ O ⊆ V ∧
      ∀ y ∈ O, y ∈ interior (S.M'.emb ⁻¹' c₃.dom) ∧
        cc c₃ (S.kM' c₃) (S.M'.emb y) ∈ G.W ∧ S.incl y ∈ interior (S.M.emb ⁻¹' G.c.dom) := by
  obtain ⟨Ω, hΩ, hpre⟩ := (emb_isEmbedding S.hM').isInducing.isOpen_iff.1
    (hV.inter (isOpen_interior (s := S.M'.emb ⁻¹' c₃.dom)))
  have hxΩ : S.M'.emb x ∈ Ω := by
    rw [← mem_preimage, hpre]
    exact ⟨hxV, hx⟩
  obtain ⟨W₀, hW₀, hW₀ne, hW₀o, hW₀Ω⟩ := exists_open_ci c₃ (S.kM' c₃)
    (interior_subset (s := S.M'.emb ⁻¹' c₃.dom) hx) hΩ hxΩ
  obtain ⟨y₀, hy₀⟩ := hW₀ne
  obtain ⟨c₀, r, hr, -, hnhd⟩ := S.exists_ball c₃ (hW₀o hy₀)
  obtain ⟨G₁, hG₁⟩ := S.exists_germ c₃ c₀ (hW₀.inter isOpen_ball) ⟨y₀, hy₀, mem_ball_self hr⟩
    (inter_subset_left.trans hW₀o) (fun z hz => hnhd z hz.2)
  obtain ⟨G, hGc, hGW, -⟩ := S.transfer c₃ G₁ c₀ (fun y hy => hnhd y (hG₁ hy).2)
  have hGW₀ : G.W ⊆ W₀ ∩ ball y₀ r := hGW.trans hG₁
  have hmemV : ∀ y, S.M'.emb y ∈ Ω → y ∈ V ∩ interior (S.M'.emb ⁻¹' c₃.dom) := by
    intro y hy
    rw [← hpre]
    exact hy
  have hdom : ∀ y ∈ S.M'.emb ⁻¹' Ω, S.M'.emb y ∈ c₃.dom := fun y hy =>
    interior_subset (s := S.M'.emb ⁻¹' c₃.dom) (hmemV y hy).2
  have hemb : Continuous S.M'.emb := (emb_isEmbedding S.hM').continuous
  set O : Set S.M'.space := S.M'.emb ⁻¹' Ω ∩
    (fun y => cc c₃ (S.kM' c₃) (S.M'.emb y)) ⁻¹' G.W with hO
  have hOo : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (hΩ.preimage hemb) G.isOpen
    exact (continuousOn_cc c₃ _).comp hemb.continuousOn hdom
  refine ⟨G, O, hOo, ?_, fun y hy => (hmemV y hy.1).1, fun y hy => ?_⟩
  · obtain ⟨w, hw⟩ := G.nonempty
    obtain ⟨y, hy⟩ := S.ci_mem_carrier c₃ (G.sub_cube hw)
    refine ⟨y, ?_, ?_⟩
    · change S.M'.emb y ∈ Ω
      rw [hy]
      exact hW₀Ω w (hGW₀ hw).1
    · change cc c₃ (S.kM' c₃) (S.M'.emb y) ∈ G.W
      rw [hy, cc_ci c₃ _ (G.sub_cube hw)]
      exact hw
  · refine ⟨(hmemV y hy.1).2, hy.2, ?_⟩
    have h1 := hnhd _ (hGW₀ hy.2).2
    rw [ci_cc c₃ _ (hdom y hy.1), S.φ_emb, ← hGc] at h1
    exact mem_interior_iff_mem_nhds.2 ((mem_nhdsWithin_carrier S.hM _ _).1 h1)

/-- The face germ read in the coordinates of the two charts. -/
theorem germ_map (S : Setup) {c₃ : BallChart S.M'.carrier} (G : S.FGerm c₃) {y : S.M'.space}
    (hy : y ∈ interior (S.M'.emb ⁻¹' c₃.dom))
    (hW : cc c₃ (S.kM' c₃) (S.M'.emb y) ∈ G.W) :
    castE (S.kM G.c) (G.c.map (S.M.emb (S.incl y))) =
      G.L (cc c₃ (S.kM' c₃) (S.M'.emb y)) := by
  have h := G.eq _ hW
  unfold Setup.face at h
  rw [ci_cc c₃ _ (interior_subset (s := S.M'.emb ⁻¹' c₃.dom) hy), S.φ_emb] at h
  exact h

/-! ### Reindexing -/

theorem drop_append_left {K n r b : ℕ} (hc : K = n + 1) (h₁ : K = r + 1 + b) (h₂ : n = r + b)
    (j₂ : Fin (n + 1)) (j₀ : Fin (r + 1)) (hj : (j₂ : ℕ) = j₀) (u : Euc (r + 1)) (v : Euc b) :
    dropL j₂ (castE hc ((splitE h₁).symm (u, v))) = (splitE h₂).symm (dropL j₀ u, v) := by
  subst h₂ hc
  funext i
  change Fin.append u v (Fin.cast h₁ (j₂.succAbove i)) = Fin.append (dropL j₀ u) v i
  refine Fin.addCases (motive := fun i => Fin.append u v (Fin.cast h₁ (j₂.succAbove i)) =
    Fin.append (dropL j₀ u) v i) (fun x => ?_) (fun y => ?_) i
  · have e : Fin.cast h₁ (j₂.succAbove (Fin.castAdd b x)) = Fin.castAdd b (j₀.succAbove x) := by
      apply Fin.ext
      simp only [Fin.coe_cast, Fin.coe_castAdd, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, hj]
      split_ifs <;> simp
    beta_reduce
    rw [e, Fin.append_left, Fin.append_left]
    rfl
  · have e : Fin.cast h₁ (j₂.succAbove (Fin.natAdd r y)) = Fin.natAdd (r + 1) y := by
      apply Fin.ext
      have : ¬ (r + (y : ℕ) < (j₀ : ℕ)) := by
        have := j₀.2
        omega
      simp only [Fin.coe_cast, Fin.coe_natAdd, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, hj,
        this, if_false, Fin.val_succ]
      omega
    beta_reduce
    rw [e, Fin.append_right, Fin.append_right]

theorem drop_append_right {K n a r : ℕ} (hc : K = n + 1) (h₁ : K = a + (r + 1)) (h₂ : n = a + r)
    (j₂ : Fin (n + 1)) (j₀ : Fin (r + 1)) (hj : (j₂ : ℕ) = a + j₀) (u : Euc a) (v : Euc (r + 1)) :
    dropL j₂ (castE hc ((splitE h₁).symm (u, v))) = (splitE h₂).symm (u, dropL j₀ v) := by
  subst h₂ hc
  funext i
  change Fin.append u v (Fin.cast h₁ (j₂.succAbove i)) = Fin.append u (dropL j₀ v) i
  refine Fin.addCases (motive := fun i => Fin.append u v (Fin.cast h₁ (j₂.succAbove i)) =
    Fin.append u (dropL j₀ v) i) (fun x => ?_) (fun y => ?_) i
  · have e : Fin.cast h₁ (j₂.succAbove (Fin.castAdd r x)) = Fin.castAdd (r + 1) x := by
      apply Fin.ext
      have : (x : ℕ) < a + (j₀ : ℕ) := by
        have := x.2
        omega
      simp only [Fin.coe_cast, Fin.coe_castAdd, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, hj,
        this, if_true]
    beta_reduce
    rw [e, Fin.append_left, Fin.append_left]
  · have e : Fin.cast h₁ (j₂.succAbove (Fin.natAdd a y)) = Fin.natAdd a (j₀.succAbove y) := by
      apply Fin.ext
      simp only [Fin.coe_cast, Fin.coe_natAdd, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, hj,
        add_lt_add_iff_left]
      split_ifs <;> simp [add_assoc]
    beta_reduce
    rw [e, Fin.append_right, Fin.append_right]
    rfl

theorem det_split {a b n : ℕ} (h : n = a + b) (A : Euc a →ₗ[ℝ] Euc a) (B : Euc b →ₗ[ℝ] Euc b)
    (Q : Euc n →ₗ[ℝ] Euc n) :
    LinearMap.det ((splitE h).symm.toLinearMap ∘ₗ A.prodMap B ∘ₗ (splitE h).toLinearMap ∘ₗ Q) =
      LinearMap.det A * LinearMap.det B * LinearMap.det Q := by
  have e : (splitE h).symm.toLinearMap ∘ₗ A.prodMap B ∘ₗ (splitE h).toLinearMap ∘ₗ Q =
      ((splitE h).symm.toLinearMap ∘ₗ A.prodMap B ∘ₗ (splitE h).symm.symm.toLinearMap) ∘ₗ Q :=
    LinearMap.ext fun _ => rfl
  rw [e, LinearMap.det_comp, LinearMap.det_conj, det_prodMap_euc]

theorem det_left {K n a m b r : ℕ} (hc : K = n + 1) (h₁ : K = m + b) (h₂ : n = a + b)
    (hm : m = r + 1) (ha : a = r) (j₂ : Fin (n + 1)) (j₀ : Fin (r + 1))
    (hj : (j₂ : ℕ) = j₀) (L : Euc r →ₗ[ℝ] Euc (r + 1)) (Q : Euc n →ₗ[ℝ] Euc n) :
    LinearMap.det (dropL j₂ ∘ₗ (castE hc).toLinearMap ∘ₗ (splitE h₁).symm.toLinearMap ∘ₗ
      ((castE hm.symm).toLinearMap ∘ₗ L ∘ₗ (castE ha).toLinearMap).prodMap
        (LinearMap.id : Euc b →ₗ[ℝ] Euc b) ∘ₗ (splitE h₂).toLinearMap ∘ₗ Q) =
      LinearMap.det (dropL j₀ ∘ₗ L) * LinearMap.det Q := by
  subst hm ha
  have e : dropL j₂ ∘ₗ (castE hc).toLinearMap ∘ₗ (splitE h₁).symm.toLinearMap ∘ₗ
      ((castE (rfl : a + 1 = a + 1)).toLinearMap ∘ₗ L ∘ₗ
        (castE (rfl : a = a)).toLinearMap).prodMap (LinearMap.id : Euc b →ₗ[ℝ] Euc b) ∘ₗ
      (splitE h₂).toLinearMap ∘ₗ Q =
      (splitE h₂).symm.toLinearMap ∘ₗ (dropL j₀ ∘ₗ L).prodMap (LinearMap.id : Euc b →ₗ[ℝ] Euc b)
        ∘ₗ (splitE h₂).toLinearMap ∘ₗ Q := by
    refine LinearMap.ext fun v => ?_
    exact drop_append_left hc h₁ h₂ j₂ j₀ hj _ _
  rw [e, det_split, LinearMap.det_id, mul_one]

theorem det_right {K n a m b r : ℕ} (hc : K = n + 1) (h₁ : K = a + m) (h₂ : n = a + b)
    (hm : m = r + 1) (hb : b = r) (j₂ : Fin (n + 1)) (j₀ : Fin (r + 1))
    (hj : (j₂ : ℕ) = a + j₀) (L : Euc r →ₗ[ℝ] Euc (r + 1)) (Q : Euc n →ₗ[ℝ] Euc n) :
    LinearMap.det (dropL j₂ ∘ₗ (castE hc).toLinearMap ∘ₗ (splitE h₁).symm.toLinearMap ∘ₗ
      (LinearMap.id : Euc a →ₗ[ℝ] Euc a).prodMap
        ((castE hm.symm).toLinearMap ∘ₗ L ∘ₗ (castE hb).toLinearMap) ∘ₗ
      (splitE h₂).toLinearMap ∘ₗ Q) = LinearMap.det (dropL j₀ ∘ₗ L) * LinearMap.det Q := by
  subst hm hb
  have e : dropL j₂ ∘ₗ (castE hc).toLinearMap ∘ₗ (splitE h₁).symm.toLinearMap ∘ₗ
      (LinearMap.id : Euc a →ₗ[ℝ] Euc a).prodMap
        ((castE (rfl : b + 1 = b + 1)).toLinearMap ∘ₗ L ∘ₗ
          (castE (rfl : b = b)).toLinearMap) ∘ₗ (splitE h₂).toLinearMap ∘ₗ Q =
      (splitE h₂).symm.toLinearMap ∘ₗ (LinearMap.id : Euc a →ₗ[ℝ] Euc a).prodMap (dropL j₀ ∘ₗ L)
        ∘ₗ (splitE h₂).toLinearMap ∘ₗ Q := by
    refine LinearMap.ext fun v => ?_
    exact drop_append_right hc h₁ h₂ j₂ j₀ hj _ _
  rw [e, det_split, LinearMap.det_id, one_mul]

/-! ### Faces in the first factor -/

set_option maxHeartbeats 3000000 in
theorem face_left (S : Setup) {N : PLCellsData} (hN : N.IsPLCells)
    (ε : Orientation S.M.carrier) (ε' : Orientation N.carrier) (εs : Orientation S.M'.carrier)
    (εp : Orientation (S.M.prod N).carrier) (η : Orientation (S.M'.prod N).carrier)
    (hF : IsFaceOrientation S.incl ε εs) (hP : IsProductOrientation ε ε' εp)
    (hQ : IsProductOrientation εs ε' η) :
    IsFaceOrientation (M := S.M.prod N) (M' := S.M'.prod N) (fun x => (S.incl x.1, x.2)) εp η := by
  intro c c'' h j b z U g _ hU hfac hg
  have htop : PLCellsData.topology (S.M'.prod N) = instTopologicalSpaceProd :=
    (pe_isEmbedding S.hM' hN).isInducing.eq_induced.symm
  rw [htop] at hU
  have hU' : U ∈ @nhds (S.M'.space × N.space) instTopologicalSpaceProd (z.1, z.2) := hU
  obtain ⟨U₁, U₂, hU₁, hz₁, hU₂, hz₂, hUU⟩ := mem_nhds_prod_iff'.1 hU'
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : BallChart S.M'.carrier, z.1 ∈ interior (S.M'.emb ⁻¹' c₃.dom) :=
    ⟨chartAt S.hM' z.1, mem_interior_chartAt S.hM' _⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : BallChart N.carrier, z.2 ∈ interior (N.emb ⁻¹' c₂.dom) :=
    ⟨chartAt hN z.2, mem_interior_chartAt hN _⟩
  obtain ⟨G, O, hOo, ⟨y₀, hy₀⟩, hOU, hO⟩ := exists_face_open S c₃ hU₁ hz₁ hc₃
  set OQ : Set (S.M'.space × N.space) := O ×ˢ (U₂ ∩ interior (N.emb ⁻¹' c₂.dom)) with hOQdef
  have hOQU : OQ ⊆ U := (prod_mono hOU inter_subset_left).trans hUU
  have hOQo : IsOpen OQ := hOo.prod (hU₂.inter isOpen_interior)
  have hOQ₀ : (y₀, z.2) ∈ OQ := ⟨hy₀, hz₂, hc₂⟩
  obtain ⟨Ω, hΩ, hpre⟩ := (pe_isEmbedding S.hM' hN).isInducing.isOpen_iff.1 hOQo
  have hx₀dom : pe S.M' N (y₀, z.2) ∈ c''.dom := (hfac _ (hOQU hOQ₀)).1
  have hx₀Ω : pe S.M' N (y₀, z.2) ∈ Ω := by
    rw [← mem_preimage, hpre]
    exact hOQ₀
  obtain ⟨W₁, hW₁, hW₁ne, hW₁o, hW₁Ω⟩ := exists_open_cinv c'' hx₀dom hΩ hx₀Ω
  have hpts : ∀ w ∈ W₁, ∃ x ∈ OQ, pe S.M' N x = cinv c'' w := by
    intro w hw
    obtain ⟨x, hx⟩ := exists_point c'' (openCube_subset_cube _ (hW₁o hw))
    refine ⟨x, ?_, hx⟩
    rw [← hpre, mem_preimage, hx]
    exact hW₁Ω w hw
  have h₂ : c''.k = c₃.k + c₂.k := by
    rw [prod_k S.hM' hN c'', chart_k S.hM' c₃, chart_k hN c₂]
  have hover : Over c'' c₃ c₂ W₁ := by
    intro w hw
    obtain ⟨x, hxQ, hx⟩ := hpts w hw
    exact ⟨x, hx, (hO x.1 hxQ.1).1, hxQ.2.2⟩
  obtain ⟨H, hH1, hH2, hHW, -⟩ := exists_piece c'' c₃ c₂ h₂ hW₁ hW₁ne hW₁o hover
  obtain ⟨Hc₁, Hc₂, Hh, HW, HWo, HWne, HWs, HL, Hmem⟩ := H
  dsimp only at hH1 hH2 hHW
  subst hH1 hH2
  set H : Germ c'' := ⟨Hc₁, Hc₂, Hh, HW, HWo, HWne, HWs, HL, Hmem⟩ with hH
  have : Nonempty (S.M'.space × N.space) := ⟨z⟩
  set x : Euc c''.k → S.M'.space × N.space :=
    fun w => Function.invFun (pe S.M' N) (cinv c'' w) with hxdef
  have hx : ∀ w ∈ HW, pe S.M' N (x w) = cinv c'' w ∧ x w ∈ OQ ∧
      qmap Hc₁ Hc₂ Hh (x w) = HL w := by
    intro w hw
    obtain ⟨x', hx', -, -, hq⟩ := Hmem w hw
    have e : pe S.M' N (x w) = cinv c'' w := Function.invFun_eq ⟨x', hx'⟩
    have e' : x w = x' := pe_injective S.hM' hN (e.trans hx'.symm)
    obtain ⟨y, hyQ, hy⟩ := hpts w (hHW hw)
    have e'' : x w = y := pe_injective S.hM' hN (e.trans hy.symm)
    exact ⟨e, e'' ▸ hyQ, e' ▸ hq⟩
  have h₁ : c.k = G.c.k + Hc₂.k := by
    rw [prod_k S.hM hN c, chart_k S.hM G.c, chart_k hN Hc₂]
  have hm : G.c.k = S.n + 1 := S.kM G.c
  have ha : Hc₁.k = S.n := S.kM' Hc₁
  set Φ : Euc Hc₁.k →ₗ[ℝ] Euc G.c.k :=
    (castE hm.symm).toLinearMap ∘ₗ G.L.linear ∘ₗ (castE ha).toLinearMap with hΦ
  set Φa : Euc Hc₁.k →ᵃ[ℝ] Euc G.c.k := (castE hm.symm).toLinearMap.toAffineMap.comp
    (G.L.comp (castE ha).toLinearMap.toAffineMap) with hΦa
  have hΦlin : ∀ v, Φa v = Φ v + Φa 0 := fun v => by
    have := affine_add Φa 0 v
    rw [zero_add] at this
    rw [this, add_comm]
    rfl
  set Ψ : Euc c''.k →ᵃ[ℝ] Euc c.k :=
    ((splitE h₁).symm.toLinearMap ∘ₗ Φ.prodMap (LinearMap.id : Euc Hc₂.k →ₗ[ℝ] Euc Hc₂.k) ∘ₗ
      (splitE h₂).toLinearMap).toAffineMap.comp HL +
    AffineMap.const ℝ (Euc c''.k) ((splitE h₁).symm (Φa 0, 0)) with hΨ
  have hΨv : ∀ w, Ψ w = (splitE h₁).symm (Φa (splitE h₂ (HL w)).1, (splitE h₂ (HL w)).2) := by
    intro w
    change (splitE h₁).symm (Φ (splitE h₂ (HL w)).1, (splitE h₂ (HL w)).2) +
      (splitE h₁).symm (Φa 0, 0) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, ← hΦlin]
  have hΨlin : Ψ.linear = (splitE h₁).symm.toLinearMap ∘ₗ
      Φ.prodMap (LinearMap.id : Euc Hc₂.k →ₗ[ℝ] Euc Hc₂.k) ∘ₗ (splitE h₂).toLinearMap ∘ₗ
      HL.linear := by
    refine LinearMap.ext fun v => ?_
    change (splitE h₁).symm (Φ (splitE h₂ (HL.linear v)).1, (splitE h₂ (HL.linear v)).2) + 0 = _
    rw [add_zero]
    rfl
  set p : Euc c''.k → S.M.space × N.space := fun w => (S.incl (x w).1, (x w).2) with hp
  have hsplit : ∀ w ∈ HW, splitE h₂ (HL w) =
      (Hc₁.map (S.M'.emb (x w).1), Hc₂.map (N.emb (x w).2)) := by
    intro w hw
    rw [← (hx w hw).2.2]
    exact (splitE h₂).apply_symm_apply _
  have hcoord : ∀ w ∈ HW, Φa (splitE h₂ (HL w)).1 = G.c.map (S.M.emb (S.incl (x w).1)) := by
    intro w hw
    rw [hsplit w hw]
    have hOx := hO (x w).1 (hx w hw).2.1.1
    have e := germ_map S G hOx.1 hOx.2.1
    change (castE hm).symm (G.L (cc Hc₁ (S.kM' Hc₁) (S.M'.emb (x w).1))) = _
    rw [← e]
    exact (castE hm).symm_apply_apply _
  have hint : ∀ w ∈ HW, (p w).1 ∈ interior (S.M.emb ⁻¹' G.c.dom) ∧
      (p w).2 ∈ interior (N.emb ⁻¹' Hc₂.dom) ∧ qmap G.c Hc₂ h₁ (p w) = Ψ w := by
    intro w hw
    refine ⟨(hO (x w).1 (hx w hw).2.1.1).2.2, (hx w hw).2.1.2.2, ?_⟩
    rw [hΨv, hcoord w hw, hsplit w hw]
    rfl
  set j₂ : Fin (c''.k + 1) := ⟨G.j.val, by
    have h1 : (G.j : ℕ) < S.n + 1 := G.j.2
    omega⟩ with hj₂
  have hfacet₂ : ∀ w ∈ HW, castE h (Ψ w) j₂ = if G.b then 1 else 0 := by
    intro w hw
    have e : Fin.cast h₁ (Fin.cast h.symm j₂) = Fin.castAdd Hc₂.k (Fin.cast hm.symm G.j) :=
      Fin.ext rfl
    rw [hΨv]
    change Fin.append (Φa (splitE h₂ (HL w)).1) (splitE h₂ (HL w)).2
      (Fin.cast h₁ (Fin.cast h.symm j₂)) = _
    rw [e, Fin.append_left, hsplit w hw]
    have hOx := hO (x w).1 (hx w hw).2.1.1
    change G.L (cc Hc₁ (S.kM' Hc₁) (S.M'.emb (x w).1)) G.j = _
    exact G.facet _ hOx.2.1
  set k₀ : Euc c''.k := dropCoord h j (c.map (pe S.M N (S.incl z.1, z.2))) -
    g (c''.map (pe S.M' N z)) with hk₀
  have hface : ∀ w ∈ HW, pe S.M N (p w) ∈ c.dom ∧ castE h (c.map (pe S.M N (p w))) =
      Fin.insertNth (α := fun _ => ℝ) (Fin.cast h j) (if b then (1 : ℝ) else 0) (g w + k₀) := by
    intro w hw
    have hxU : x w ∈ U := hOQU (hx w hw).2.1
    obtain ⟨-, h2, h3⟩ := hfac _ hxU
    refine ⟨h2, ?_⟩
    have h4 := hg _ hxU
    have e1 : c''.map (pe S.M' N (x w)) = w := by
      rw [(hx w hw).1]
      exact cmap_cinv c'' (openCube_subset_cube _ (HWs hw))
    have h5 : g (c''.map (pe S.M' N (x w)) - c''.map (pe S.M' N z)) =
        dropCoord h j (c.map (pe S.M N (p w))) -
          dropCoord h j (c.map (pe S.M N (S.incl z.1, z.2))) := h4
    rw [e1, map_sub] at h5
    have h6 : dropCoord h j (c.map (pe S.M N (p w))) = g w + k₀ := by
      rw [hk₀]
      rw [sub_eq_iff_eq_add] at h5
      rw [h5]
      abel
    funext i
    refine Fin.succAboveCases (Fin.cast h j) ?_ (fun k => ?_) i
    · rw [Fin.insertNth_apply_same]
      exact h3
    · rw [Fin.insertNth_apply_succAbove, ← h6]
      rfl
  have hpinj : InjOn p HW := by
    intro w hw w' hw' e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have e3 : x w = x w' := Prod.ext (S.inj e1) e2
    have e4 : cinv c'' w = cinv c'' w' := by
      rw [← (hx w hw).1, ← (hx w' hw').1, e3]
    exact cinv_injOn c'' (openCube_subset_cube _ (HWs hw)) (openCube_subset_cube _ (HWs hw')) e4
  have key := facet_comparison S.hM hN ε ε' εp hP c h G.c Hc₂ h₁ HWo HWne p Ψ hint j₂ G.b
    hfacet₂ (Fin.cast h j) b g k₀ hface hpinj
  have hdet : LinearMap.det (dropL j₂ ∘ₗ (castE h).toLinearMap ∘ₗ Ψ.linear) =
      LinearMap.det (dropL G.j ∘ₗ G.L.linear) * LinearMap.det HL.linear := by
    rw [hΨlin]
    exact det_left h h₁ h₂ hm ha j₂ G.j rfl G.L.linear HL.linear
  have hHd : LinearMap.det HL.linear ≠ 0 := H.det_ne S.hM' hN
  have hη : η.sign c'' = εs.sign Hc₁ * ε'.sign Hc₂ * signOf (LinearMap.det HL.linear) :=
    product_sign S.hM' hN εs ε' η hQ H
  have hεs : εs.sign Hc₁ = ε.sign G.c * facetSign G.j G.b *
      signOf (LinearMap.det (dropL G.j ∘ₗ G.L.linear)) := face_sign S ε εs hF Hc₁ G
  change η.sign c'' = εp.sign c * facetSign (Fin.cast h j) b * signOf (LinearMap.det g)
  have hfs : facetSign j₂ G.b = facetSign G.j G.b := rfl
  rw [key, hdet, signOf_mul G.drop_det_ne hHd, hfs, hη, hεs]
  ac_rfl

/-! ### Faces in the second factor -/

set_option maxHeartbeats 3000000 in
theorem face_right (S : Setup) {K : PLCellsData} (hK : K.IsPLCells)
    (ε : Orientation K.carrier) (ε' : Orientation S.M.carrier) (εs : Orientation S.M'.carrier)
    (εp : Orientation (K.prod S.M).carrier) (η : Orientation (K.prod S.M').carrier)
    (hF : IsFaceOrientation S.incl ε' εs) (hP : IsProductOrientation ε ε' εp)
    (hQ : IsProductOrientation ε εs η) :
    IsFaceOrientation (M := K.prod S.M) (M' := K.prod S.M') (fun x => (x.1, S.incl x.2)) εp
      (if Even K.topDim then η else -η) := by
  intro c c'' h j b z U g _ hU hfac hg
  have htop : PLCellsData.topology (K.prod S.M') = instTopologicalSpaceProd :=
    (pe_isEmbedding hK S.hM').isInducing.eq_induced.symm
  rw [htop] at hU
  have hU' : U ∈ @nhds (K.space × S.M'.space) instTopologicalSpaceProd (z.1, z.2) := hU
  obtain ⟨U₁, U₂, hU₁, hz₁, hU₂, hz₂, hUU⟩ := mem_nhds_prod_iff'.1 hU'
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : BallChart K.carrier, z.1 ∈ interior (K.emb ⁻¹' c₁.dom) :=
    ⟨chartAt hK z.1, mem_interior_chartAt hK _⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : BallChart S.M'.carrier, z.2 ∈ interior (S.M'.emb ⁻¹' c₃.dom) :=
    ⟨chartAt S.hM' z.2, mem_interior_chartAt S.hM' _⟩
  obtain ⟨G, O, hOo, ⟨y₀, hy₀⟩, hOU, hO⟩ := exists_face_open S c₃ hU₂ hz₂ hc₃
  set OQ : Set (K.space × S.M'.space) := (U₁ ∩ interior (K.emb ⁻¹' c₁.dom)) ×ˢ O with hOQdef
  have hOQU : OQ ⊆ U := (prod_mono inter_subset_left hOU).trans hUU
  have hOQo : IsOpen OQ := (hU₁.inter isOpen_interior).prod hOo
  have hOQ₀ : (z.1, y₀) ∈ OQ := ⟨⟨hz₁, hc₁⟩, hy₀⟩
  obtain ⟨Ω, hΩ, hpre⟩ := (pe_isEmbedding hK S.hM').isInducing.isOpen_iff.1 hOQo
  have hx₀dom : pe K S.M' (z.1, y₀) ∈ c''.dom := (hfac _ (hOQU hOQ₀)).1
  have hx₀Ω : pe K S.M' (z.1, y₀) ∈ Ω := by
    rw [← mem_preimage, hpre]
    exact hOQ₀
  obtain ⟨W₁, hW₁, hW₁ne, hW₁o, hW₁Ω⟩ := exists_open_cinv c'' hx₀dom hΩ hx₀Ω
  have hpts : ∀ w ∈ W₁, ∃ x ∈ OQ, pe K S.M' x = cinv c'' w := by
    intro w hw
    obtain ⟨x, hx⟩ := exists_point c'' (openCube_subset_cube _ (hW₁o hw))
    refine ⟨x, ?_, hx⟩
    rw [← hpre, mem_preimage, hx]
    exact hW₁Ω w hw
  have h₂ : c''.k = c₁.k + c₃.k := by
    rw [prod_k hK S.hM' c'', chart_k hK c₁, chart_k S.hM' c₃]
  have hover : Over c'' c₁ c₃ W₁ := by
    intro w hw
    obtain ⟨x, hxQ, hx⟩ := hpts w hw
    exact ⟨x, hx, hxQ.1.2, (hO x.2 hxQ.2).1⟩
  obtain ⟨H, hH1, hH2, hHW, -⟩ := exists_piece c'' c₁ c₃ h₂ hW₁ hW₁ne hW₁o hover
  obtain ⟨Hc₁, Hc₂, Hh, HW, HWo, HWne, HWs, HL, Hmem⟩ := H
  dsimp only at hH1 hH2 hHW
  subst hH1 hH2
  set H : Germ c'' := ⟨Hc₁, Hc₂, Hh, HW, HWo, HWne, HWs, HL, Hmem⟩ with hH
  have : Nonempty (K.space × S.M'.space) := ⟨z⟩
  set x : Euc c''.k → K.space × S.M'.space :=
    fun w => Function.invFun (pe K S.M') (cinv c'' w) with hxdef
  have hx : ∀ w ∈ HW, pe K S.M' (x w) = cinv c'' w ∧ x w ∈ OQ ∧
      qmap Hc₁ Hc₂ Hh (x w) = HL w := by
    intro w hw
    obtain ⟨x', hx', -, -, hq⟩ := Hmem w hw
    have e : pe K S.M' (x w) = cinv c'' w := Function.invFun_eq ⟨x', hx'⟩
    have e' : x w = x' := pe_injective hK S.hM' (e.trans hx'.symm)
    obtain ⟨y, hyQ, hy⟩ := hpts w (hHW hw)
    have e'' : x w = y := pe_injective hK S.hM' (e.trans hy.symm)
    exact ⟨e, e'' ▸ hyQ, e' ▸ hq⟩
  have h₁ : c.k = Hc₁.k + G.c.k := by
    rw [prod_k hK S.hM c, chart_k hK Hc₁, chart_k S.hM G.c]
  have hm : G.c.k = S.n + 1 := S.kM G.c
  have hb : Hc₂.k = S.n := S.kM' Hc₂
  set Φ : Euc Hc₂.k →ₗ[ℝ] Euc G.c.k :=
    (castE hm.symm).toLinearMap ∘ₗ G.L.linear ∘ₗ (castE hb).toLinearMap with hΦ
  set Φa : Euc Hc₂.k →ᵃ[ℝ] Euc G.c.k := (castE hm.symm).toLinearMap.toAffineMap.comp
    (G.L.comp (castE hb).toLinearMap.toAffineMap) with hΦa
  have hΦlin : ∀ v, Φa v = Φ v + Φa 0 := fun v => by
    have := affine_add Φa 0 v
    rw [zero_add] at this
    rw [this, add_comm]
    rfl
  set Ψ : Euc c''.k →ᵃ[ℝ] Euc c.k :=
    ((splitE h₁).symm.toLinearMap ∘ₗ (LinearMap.id : Euc Hc₁.k →ₗ[ℝ] Euc Hc₁.k).prodMap Φ ∘ₗ
      (splitE h₂).toLinearMap).toAffineMap.comp HL +
    AffineMap.const ℝ (Euc c''.k) ((splitE h₁).symm (0, Φa 0)) with hΨ
  have hΨv : ∀ w, Ψ w = (splitE h₁).symm ((splitE h₂ (HL w)).1, Φa (splitE h₂ (HL w)).2) := by
    intro w
    change (splitE h₁).symm ((splitE h₂ (HL w)).1, Φ (splitE h₂ (HL w)).2) +
      (splitE h₁).symm (0, Φa 0) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, ← hΦlin]
  have hΨlin : Ψ.linear = (splitE h₁).symm.toLinearMap ∘ₗ
      (LinearMap.id : Euc Hc₁.k →ₗ[ℝ] Euc Hc₁.k).prodMap Φ ∘ₗ (splitE h₂).toLinearMap ∘ₗ
      HL.linear := by
    refine LinearMap.ext fun v => ?_
    change (splitE h₁).symm ((splitE h₂ (HL.linear v)).1, Φ (splitE h₂ (HL.linear v)).2) + 0 = _
    rw [add_zero]
    rfl
  set p : Euc c''.k → K.space × S.M.space := fun w => ((x w).1, S.incl (x w).2) with hp
  have hsplit : ∀ w ∈ HW, splitE h₂ (HL w) =
      (Hc₁.map (K.emb (x w).1), Hc₂.map (S.M'.emb (x w).2)) := by
    intro w hw
    rw [← (hx w hw).2.2]
    exact (splitE h₂).apply_symm_apply _
  have hcoord : ∀ w ∈ HW, Φa (splitE h₂ (HL w)).2 = G.c.map (S.M.emb (S.incl (x w).2)) := by
    intro w hw
    rw [hsplit w hw]
    have hOx := hO (x w).2 (hx w hw).2.1.2
    have e := germ_map S G hOx.1 hOx.2.1
    change (castE hm).symm (G.L (cc Hc₂ (S.kM' Hc₂) (S.M'.emb (x w).2))) = _
    rw [← e]
    exact (castE hm).symm_apply_apply _
  have hint : ∀ w ∈ HW, (p w).1 ∈ interior (K.emb ⁻¹' Hc₁.dom) ∧
      (p w).2 ∈ interior (S.M.emb ⁻¹' G.c.dom) ∧ qmap Hc₁ G.c h₁ (p w) = Ψ w := by
    intro w hw
    refine ⟨(hx w hw).2.1.1.2, (hO (x w).2 (hx w hw).2.1.2).2.2, ?_⟩
    rw [hΨv, hcoord w hw, hsplit w hw]
    rfl
  set j₂ : Fin (c''.k + 1) := ⟨Hc₁.k + G.j.val, by
    have h1 : (G.j : ℕ) < S.n + 1 := G.j.2
    omega⟩ with hj₂
  have hfacet₂ : ∀ w ∈ HW, castE h (Ψ w) j₂ = if G.b then 1 else 0 := by
    intro w hw
    have e : Fin.cast h₁ (Fin.cast h.symm j₂) = Fin.natAdd Hc₁.k (Fin.cast hm.symm G.j) :=
      Fin.ext rfl
    rw [hΨv]
    change Fin.append (splitE h₂ (HL w)).1 (Φa (splitE h₂ (HL w)).2)
      (Fin.cast h₁ (Fin.cast h.symm j₂)) = _
    rw [e, Fin.append_right, hsplit w hw]
    have hOx := hO (x w).2 (hx w hw).2.1.2
    change G.L (cc Hc₂ (S.kM' Hc₂) (S.M'.emb (x w).2)) G.j = _
    exact G.facet _ hOx.2.1
  set k₀ : Euc c''.k := dropCoord h j (c.map (pe K S.M (z.1, S.incl z.2))) -
    g (c''.map (pe K S.M' z)) with hk₀
  have hface : ∀ w ∈ HW, pe K S.M (p w) ∈ c.dom ∧ castE h (c.map (pe K S.M (p w))) =
      Fin.insertNth (α := fun _ => ℝ) (Fin.cast h j) (if b then (1 : ℝ) else 0) (g w + k₀) := by
    intro w hw
    have hxU : x w ∈ U := hOQU (hx w hw).2.1
    obtain ⟨-, h2, h3⟩ := hfac _ hxU
    refine ⟨h2, ?_⟩
    have h4 := hg _ hxU
    have e1 : c''.map (pe K S.M' (x w)) = w := by
      rw [(hx w hw).1]
      exact cmap_cinv c'' (openCube_subset_cube _ (HWs hw))
    have h5 : g (c''.map (pe K S.M' (x w)) - c''.map (pe K S.M' z)) =
        dropCoord h j (c.map (pe K S.M (p w))) -
          dropCoord h j (c.map (pe K S.M (z.1, S.incl z.2))) := h4
    rw [e1, map_sub] at h5
    have h6 : dropCoord h j (c.map (pe K S.M (p w))) = g w + k₀ := by
      rw [hk₀]
      rw [sub_eq_iff_eq_add] at h5
      rw [h5]
      abel
    funext i
    refine Fin.succAboveCases (Fin.cast h j) ?_ (fun k => ?_) i
    · rw [Fin.insertNth_apply_same]
      exact h3
    · rw [Fin.insertNth_apply_succAbove, ← h6]
      rfl
  have hpinj : InjOn p HW := by
    intro w hw w' hw' e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have e3 : x w = x w' := Prod.ext e1 (S.inj e2)
    have e4 : cinv c'' w = cinv c'' w' := by
      rw [← (hx w hw).1, ← (hx w' hw').1, e3]
    exact cinv_injOn c'' (openCube_subset_cube _ (HWs hw)) (openCube_subset_cube _ (HWs hw')) e4
  have key := facet_comparison hK S.hM ε ε' εp hP c h Hc₁ G.c h₁ HWo HWne p Ψ hint j₂ G.b
    hfacet₂ (Fin.cast h j) b g k₀ hface hpinj
  have hdet : LinearMap.det (dropL j₂ ∘ₗ (castE h).toLinearMap ∘ₗ Ψ.linear) =
      LinearMap.det (dropL G.j ∘ₗ G.L.linear) * LinearMap.det HL.linear := by
    rw [hΨlin]
    exact det_right h h₁ h₂ hm hb j₂ G.j rfl G.L.linear HL.linear
  have hHd : LinearMap.det HL.linear ≠ 0 := H.det_ne hK S.hM'
  have hη : η.sign c'' = ε.sign Hc₁ * εs.sign Hc₂ * signOf (LinearMap.det HL.linear) :=
    product_sign hK S.hM' ε εs η hQ H
  have hεs : εs.sign Hc₂ = ε'.sign G.c * facetSign G.j G.b *
      signOf (LinearMap.det (dropL G.j ∘ₗ G.L.linear)) := face_sign S ε' εs hF Hc₂ G
  have hsgn : (if Even K.topDim then η else -η).sign c'' = (-1) ^ Hc₁.k * η.sign c'' := by
    rw [chart_k hK Hc₁]
    split_ifs with he
    · rw [he.neg_one_pow, one_mul]
    · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow, neg_one_mul]
      rfl
  have hfs : facetSign j₂ G.b = (-1) ^ Hc₁.k * facetSign G.j G.b := by
    unfold facetSign
    change (if G.b then (-1 : ℤˣ) ^ (Hc₁.k + G.j.val) else (-1) ^ (Hc₁.k + G.j.val + 1)) = _
    split_ifs
    · rw [pow_add]
    · rw [add_assoc, pow_add]
  change (if Even K.topDim then η else -η).sign c'' =
    εp.sign c * facetSign (Fin.cast h j) b * signOf (LinearMap.det g)
  rw [hsgn, key, hdet, signOf_mul G.drop_det_ne hHd, hfs, hη, hεs]
  ac_rfl

/-! ### The theorem -/

theorem productFaceOrientationLeft : ProductFaceOrientationLeft := by
  intro I I' Y Y' i i' s hdim ε ε' εs εp η hF hP hQ
  exact face_left (faceSetup Y i s hdim) (Y'.valid.1 i') ε ε' εs εp η hF hP hQ

theorem productFaceOrientationRight : ProductFaceOrientationRight := by
  intro I I' Y Y' i i' s' hdim ε ε' εs εp η hF hP hQ
  exact face_right (faceSetup Y' i' s' hdim) (Y.valid.1 i) ε ε' εs εp η hF hP hQ

/-- The faces of products of members of MF-sets and their orientations. -/
theorem proved : ProductFaceWellPosed :=
  ⟨productFaceDim, productFaceOrientationLeft, productFaceOrientationRight⟩

end ImplicitAtlas.Full.EQ.MFProductOrient

end
