import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic

/-!
# Comparing the charts of a product with charts of a face

A ball chart `c` of `M₁ × M₂` meets the image of a face of codimension one in a facet of its cube.
The passage from `c` to product charts is affine on a half ball at a general point of that facet,
so the product formula for the orientation and the face formula can be compared there.
-/

noncomputable section

open Set Filter Topology Metric

namespace ImplicitAtlas.Full.EQ.MFProductOrient

open ImplicitAtlas.Full.EQ.MFWellPosed.Product
open ImplicitAtlas.Full.EQ.MFWellPosed.Face
open Classical

/-! ### Affinity on a half ball -/

/-- A PL map on a box around a facet point is affine on a half ball around some facet point of a
given open piece of the facet. -/
theorem exists_halfball_affine {n D M : ℕ} (j : Fin n) (β : ℝ) (hβ : β = 0 ∨ β = 1)
    {q₀ : Euc n} {r : ℝ} (hr : 0 < r) (hq₀ : q₀ ∈ cube n) {f : Euc n → Euc M}
    (hpl : IsPLMap (Subtype.val : (cube n ∩ closedBall q₀ r : Set (Euc n)) → Euc n)
      (fun u => f u.1))
    (ι : Euc D →ᵃ[ℝ] Euc n) (P : Euc n → Euc D) (hP : Continuous P) (hPι : ∀ v, P (ι v) = v)
    (hιP : ∀ u, u j = β → ι (P u) = u) (hιj : ∀ v, ι v j = β)
    {V : Set (Euc D)} (hV : IsOpen V) (hne : V.Nonempty)
    (hVB : ∀ v ∈ V, ι v ∈ cube n ∧ ι v ∈ ball q₀ r) :
    ∃ v ∈ V, ∃ ρ > 0, ∃ L : Euc n →ᵃ[ℝ] Euc M, ∀ u ∈ cube n, u ∈ ball (ι v) ρ →
      u ∈ cube n ∩ closedBall q₀ r ∧ f u = L u := by
  set B : Set (Euc n) := cube n ∩ closedBall q₀ r with hBdef
  obtain ⟨T, hcov, haff⟩ := hpl
  have hBconv : Convex ℝ B :=
    ((cube_eq_pi n).symm ▸ convex_pi fun _ _ => convex_Icc (0 : ℝ) 1 :
      Convex ℝ (cube n)).inter (convex_closedBall _ _)
  have hBclosed : IsClosed B := (show IsClosed (cube n) from isClosed_Icc).inter isClosed_ball
  have hBint : (interior B).Nonempty := by
    have h1 : q₀ ∈ closure (openCube n) := by
      rw [closure_openCube]
      exact hq₀
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 (ball q₀ r) isOpen_ball (mem_ball_self hr)
    have h3 : openCube n ∩ ball q₀ r ⊆ B := fun w hw =>
      ⟨openCube_subset_cube _ hw.1, ball_subset_closedBall hw.2⟩
    exact ⟨z, interior_maximal h3 ((isOpen_openCube _).inter isOpen_ball) ⟨hz2, hz1⟩⟩
  set K : Finset (Euc n) → Set (Euc n) := fun σ => convexHull ℝ (σ : Set (Euc n)) with hK
  have hhull : ∀ σ : Finset (Euc n), IsClosed (K σ) :=
    fun σ => (σ.finite_toSet.isCompact_convexHull).isClosed
  set Tf := T.filter (fun σ => (interior (K σ ∩ B)).Nonempty) with hTf
  have hfull : B ⊆ ⋃ σ ∈ Tf, K σ := by
    have hFc : IsClosed (⋃ σ ∈ Tf, K σ) := isClosed_biUnion_finset fun σ _ => hhull σ
    have hint : interior B ⊆ ⋃ σ ∈ Tf, K σ := by
      intro z hz
      by_contra hzF
      set W := interior B \ ⋃ σ ∈ Tf, K σ with hW
      have hWo : IsOpen W := isOpen_interior.sdiff hFc
      have hWc : W ⊆ ⋃ σ ∈ T.filter (fun σ => ¬ (interior (K σ ∩ B)).Nonempty), K σ ∩ B := by
        intro w hw
        have hwB := interior_subset hw.1
        have := hcov ⟨⟨w, hwB⟩, rfl⟩
        simp only [mem_iUnion, exists_prop] at this
        obtain ⟨σ, hσ, hwσ⟩ := this
        simp only [mem_iUnion, exists_prop]
        refine ⟨σ, Finset.mem_filter.2 ⟨hσ, fun hne => hw.2 ?_⟩, hwσ, hwB⟩
        simp only [mem_iUnion, exists_prop]
        exact ⟨σ, Finset.mem_filter.2 ⟨hσ, hne⟩, hwσ⟩
      obtain ⟨σ, hσ, W', h1, h2, -, h4⟩ := exists_open_sub_of_cover _
        (fun σ : Finset (Euc n) => K σ ∩ B)
        (fun σ _ => (hhull σ).inter hBclosed) hWo ⟨z, hz, hzF⟩ hWc
      exact (Finset.mem_filter.1 hσ).2 (h2.mono (interior_maximal h4 h1))
    calc B ⊆ closure B := subset_closure
      _ = closure (interior B) :=
        (hBconv.closure_interior_eq_closure_of_nonempty_interior hBint).symm
      _ ⊆ _ := closure_minimal hint hFc
  have hιc : Continuous ι := ι.continuous_of_finiteDimensional
  obtain ⟨σ, hσ, W2, hW2o, hW2ne, hW2V, hW2σ⟩ := exists_open_sub_of_cover Tf
    (fun σ => ι ⁻¹' K σ) (fun σ _ => (hhull σ).preimage hιc) hV hne (fun v hv => by
      have : ι v ∈ B := ⟨(hVB v hv).1, ball_subset_closedBall (hVB v hv).2⟩
      simpa only [mem_iUnion, mem_preimage] using hfull this)
  obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hσ).2
  have haC : a ∈ K σ := (interior_subset ha).1
  have haopen : a ∈ openCube n := by
    rw [← interior_cube]
    exact interior_mono (inter_subset_right.trans inter_subset_left) ha
  obtain ⟨y₁, hy₁⟩ := hW2ne
  set q₁ := ι y₁ with hq₁
  have hq₁j : q₁ j = β := hιj y₁
  have haj := haopen j (mem_univ _)
  have haβ : a j - β ≠ 0 := by
    rcases hβ with h | h
    · rw [h, sub_zero]
      exact haj.1.ne'
    · rw [h]
      exact sub_ne_zero.2 haj.2.ne
  set τ : Euc n → ℝ := fun u => (u j - β) / (a j - β) with hτ
  set w : Euc n → Euc n := fun u => (1 - τ u)⁻¹ • (u - τ u • a) with hw
  have hτq : τ q₁ = 0 := by simp only [hτ, hq₁j, sub_self, zero_div]
  have hwq : w q₁ = q₁ := by simp only [hw, hτq, sub_zero, inv_one, one_smul, zero_smul]
  have hτc : Continuous τ := ((continuous_apply j).sub continuous_const).div_const _
  have hev : ∀ᶠ u in 𝓝 q₁, τ u < 1 ∧ P (w u) ∈ W2 ∧ u ∈ ball q₀ r := by
    have h1 : ∀ᶠ u in 𝓝 q₁, τ u < 1 :=
      hτc.continuousAt.eventually_lt_const (by rw [hτq]; exact one_pos)
    have hwc : ContinuousAt w q₁ := by
      refine ContinuousAt.smul ?_ (continuousAt_id.sub (hτc.continuousAt.smul continuousAt_const))
      exact (continuousAt_const.sub hτc.continuousAt).inv₀
        (by rw [hτq, sub_zero]; exact one_ne_zero)
    have h3 : ∀ᶠ u in 𝓝 q₁, P (w u) ∈ W2 :=
      (hP.continuousAt.comp hwc).preimage_mem_nhds (hW2o.mem_nhds (by
        change P (w q₁) ∈ W2
        rw [hwq, hq₁, hPι]
        exact hy₁))
    have h4 : ∀ᶠ u in 𝓝 q₁, u ∈ ball q₀ r :=
      isOpen_ball.mem_nhds (hVB y₁ (hW2V hy₁)).2
    exact h1.and (h3.and h4)
  obtain ⟨r1, hr1, hr1sub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨Lσ, hLσ⟩ := haff σ (Finset.mem_filter.1 hσ).1
  refine ⟨y₁, hW2V hy₁, r1, hr1, Lσ, fun u hu hub => ?_⟩
  obtain ⟨hτ1, hyW, hub0⟩ := hr1sub u hub
  have huB : u ∈ B := ⟨hu, ball_subset_closedBall hub0⟩
  have hτ0 : 0 ≤ τ u := by
    have h1 := hu.1 j
    have h2 := hu.2 j
    simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
    simp only [hτ]
    rcases hβ with h | h
    · rw [h, sub_zero, sub_zero]
      exact div_nonneg h1 haj.1.le
    · rw [h]
      exact div_nonneg_of_nonpos (by linarith) (by linarith [haj.2])
  have h1τ : (1 - τ u) ≠ 0 := by
    have : 0 < 1 - τ u := by linarith
    exact this.ne'
  have hwj : w u j = β := by
    have : τ u * (a j - β) = u j - β := by
      simp only [hτ]
      exact div_mul_cancel₀ _ haβ
    simp only [hw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [inv_mul_eq_iff_eq_mul₀ h1τ]
    linear_combination -this
  have hwσ : w u ∈ K σ := by
    rw [← hιP _ hwj]
    exact hW2σ hyW
  have huσ : u ∈ K σ := by
    have e : u = (1 - τ u) • w u + τ u • a := by
      simp only [hw]
      rw [smul_inv_smul₀ h1τ, sub_add_cancel]
    rw [e]
    exact (convex_convexHull ℝ (σ : Set (Euc n))) hwσ haC (by linarith) hτ0 (by ring)
  exact ⟨huB, hLσ ⟨u, huB⟩ huσ⟩

/-! ### The sign formulas at a germ -/

/-- An induced face orientation takes the value of any germ. -/
theorem face_sign (S : Setup) (ε : Orientation S.M.carrier) (εs : Orientation S.M'.carrier)
    (hF : IsFaceOrientation S.incl ε εs) (c' : BallChart S.M'.carrier) (G : S.FGerm c') :
    εs.sign c' = G.val ε := by
  have hk' := S.kM' c'
  obtain ⟨x₀, hx₀, hx₀nhd⟩ := c'.exists_nhd
  obtain ⟨Ω, hΩ, hx₀Ω, hΩsub⟩ := mem_nhdsWithin.1 hx₀nhd
  have hx₀dom : x₀ ∈ c'.dom := hΩsub ⟨hx₀Ω, hx₀⟩
  obtain ⟨O, hO, hOne, hOc, hOΩ⟩ := exists_open_ci c' hk' hx₀dom hΩ hx₀Ω
  obtain ⟨H, hH⟩ := S.exists_germ' c' hO hOne hOc
  rw [S.val_const c' ε G H]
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
    unfold Setup.face at h2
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
  have key := hF H.c c' h j H.b z U g hzU (hUo.mem_nhds hzU) hfac hgerm
  have hdg : LinearMap.det g = LinearMap.det gE := LinearMap.det_conj gE (castE hk'.symm)
  rw [key, hdg]
  rfl

/-- A product orientation takes the value of any germ. -/
theorem product_sign {M M' : PLCellsData} (hM : M.IsPLCells) (hM' : M'.IsPLCells)
    (ε₁ : Orientation M.carrier) (ε₂ : Orientation M'.carrier)
    (ε : Orientation (M.prod M').carrier) (hP : IsProductOrientation ε₁ ε₂ ε)
    {c : BallChart (M.prod M').carrier} (H : Germ c) : ε.sign c = H.val ε₁ ε₂ := by
  have htop : PLCellsData.topology (M.prod M') = instTopologicalSpaceProd :=
    (pe_isEmbedding hM hM').isInducing.eq_induced.symm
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
  have key := hP H.c₁ H.c₂ c H.h x₀ U gE.symm.toLinearMap hx₀U (by rw [← htop]; exact hnhds)
    (fun x hx => by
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

/-! ### The comparison at a facet -/

set_option maxHeartbeats 3000000 in
/-- The product formula read at a general point of a facet of a chart of the product. -/
theorem facet_comparison {M₁ M₂ : PLCellsData} (hM₁ : M₁.IsPLCells) (hM₂ : M₂.IsPLCells)
    (ε₁ : Orientation M₁.carrier) (ε₂ : Orientation M₂.carrier)
    (εp : Orientation (M₁.prod M₂).carrier) (hP : IsProductOrientation ε₁ ε₂ εp)
    (c : BallChart (M₁.prod M₂).carrier) {n : ℕ} (hc : c.k = n + 1)
    (c₁ : BallChart M₁.carrier) (c₂ : BallChart M₂.carrier) (h₁ : c.k = c₁.k + c₂.k)
    {W : Set (Euc n)} (hW : IsOpen W) (hne : W.Nonempty) (p : Euc n → M₁.space × M₂.space)
    (Ψ : Euc n →ᵃ[ℝ] Euc c.k)
    (hint : ∀ w ∈ W, (p w).1 ∈ interior (M₁.emb ⁻¹' c₁.dom) ∧
      (p w).2 ∈ interior (M₂.emb ⁻¹' c₂.dom) ∧ qmap c₁ c₂ h₁ (p w) = Ψ w)
    (j₂ : Fin (n + 1)) (b₂ : Bool)
    (h₂ : ∀ w ∈ W, castE hc (Ψ w) j₂ = if b₂ then 1 else 0)
    (j : Fin (n + 1)) (b : Bool) (g : Euc n →ₗ[ℝ] Euc n) (k₀ : Euc n)
    (hface : ∀ w ∈ W, pe M₁ M₂ (p w) ∈ c.dom ∧ castE hc (c.map (pe M₁ M₂ (p w))) =
      Fin.insertNth (α := fun _ => ℝ) j (if b then (1 : ℝ) else 0) (g w + k₀))
    (hpinj : InjOn p W) :
    εp.sign c * facetSign j b * signOf (LinearMap.det g) =
      ε₁.sign c₁ * ε₂.sign c₂ * facetSign j₂ b₂ *
        signOf (LinearMap.det (dropL j₂ ∘ₗ (castE hc).toLinearMap ∘ₗ Ψ.linear)) := by
  set β : ℝ := if b then 1 else 0 with hβ
  have hβ01 : β = 0 ∨ β = 1 := by
    rw [hβ]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  set F : Euc n →ᵃ[ℝ] Euc n := g.toAffineMap + AffineMap.const ℝ (Euc n) k₀ with hF
  have hFv : ∀ w, F w = g w + k₀ := fun w => rfl
  have hFlin : F.linear = g := by
    refine LinearMap.ext fun v => ?_
    change g v + 0 = g v
    rw [add_zero]
  have hFinj : InjOn F W := by
    intro w hw w' hw' e
    rw [hFv, hFv] at e
    have : c.map (pe M₁ M₂ (p w)) = c.map (pe M₁ M₂ (p w')) := by
      apply (castE hc).injective
      rw [(hface w hw).2, (hface w' hw').2, e]
    exact hpinj hw hw' (pe_injective hM₁ hM₂ (cmap_injOn c (hface w hw).1 (hface w' hw').1 this))
  have hginj : Function.Injective g := by
    have := linear_injective_of_injOn hW hne (L := F) hFinj
    rwa [hFlin] at this
  set E := LinearEquiv.ofInjectiveEndo g hginj with hE
  set V := F '' W with hVdef
  have hVo : IsOpen V := by
    have hi : Function.Injective F.linear := by
      rw [hFlin]
      exact hginj
    have : F '' W = affE F hi '' W := image_congr fun w _ => (affE_apply F hi w).symm
    rw [hVdef, this]
    exact isOpen_affE_image _ hW
  -- the facet of `c`, parametrized
  set ι : Euc n →ᵃ[ℝ] Euc c.k := ((castE hc.symm).toLinearMap ∘ₗ insL j).toAffineMap +
    AffineMap.const ℝ (Euc n) (castE hc.symm (Pi.single j β)) with hιdef
  have hιv : ∀ v, castE hc (ι v) = Fin.insertNth (α := fun _ => ℝ) j β v := by
    intro v
    have e : ι v = (castE hc).symm (insL j v + Pi.single j β) := by
      rw [map_add]
      rfl
    rw [e, LinearEquiv.apply_symm_apply]
    funext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i
    · rw [Pi.add_apply, insL_same, Pi.single_eq_same, zero_add, Fin.insertNth_apply_same]
    · rw [Pi.add_apply, insL_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne j k), add_zero,
        Fin.insertNth_apply_succAbove]
  have hιlin : ∀ v, ι.linear v = (castE hc).symm (insL j v) := fun v => by
    change (castE hc).symm (insL j v) + 0 = _
    rw [add_zero]
  set jc : Fin c.k := Fin.cast hc.symm j with hjc
  have hcj : ∀ u : Euc c.k, castE hc u j = u jc := fun u => rfl
  set P : Euc c.k → Euc n := fun u => dropL j (castE hc u) with hPdef
  have hPc : Continuous P :=
    (dropL j ∘ₗ (castE hc).toLinearMap).continuous_of_finiteDimensional
  have hPι : ∀ v, P (ι v) = v := by
    intro v
    change dropL j (castE hc (ι v)) = v
    rw [hιv]
    funext k
    rw [dropL_apply, Fin.insertNth_apply_succAbove]
  have hιP : ∀ u, u jc = β → ι (P u) = u := by
    intro u hu
    apply (castE hc).injective
    rw [hιv]
    funext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i
    · rw [Fin.insertNth_apply_same, hcj, hu]
    · rw [Fin.insertNth_apply_succAbove]
      exact dropL_apply j _ k
  have hιj : ∀ v, ι v jc = β := fun v => by
    change castE hc (ι v) j = β
    rw [hιv, Fin.insertNth_apply_same]
  have hyι : ∀ w ∈ W, c.map (pe M₁ M₂ (p w)) = ι (F w) := by
    intro w hw
    apply (castE hc).injective
    rw [hιv, hFv]
    exact (hface w hw).2
  have hVc : V ⊆ openCube n := by
    refine open_subset_openCube hVo ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ι (F w) ∈ cube c.k := by
      rw [← hyι w hw]
      exact cmap_mem_cube c (hface w hw).1
    have h2 : ∀ k, F w k = ι (F w) (Fin.cast hc.symm (j.succAbove k)) := fun k => by
      conv_lhs => rw [← hPι (F w)]
      rfl
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [h2]
      exact h1.1 _
    · rw [h2]
      exact h1.2 _
  obtain ⟨w₀, hw₀⟩ := hne
  set q₀ := ι (F w₀) with hq₀def
  have hq₀c : c.map (pe M₁ M₂ (p w₀)) = q₀ := hyι w₀ hw₀
  have hq₀ : q₀ ∈ cube c.k := by
    rw [← hq₀c]
    exact cmap_mem_cube c (hface w₀ hw₀).1
  obtain ⟨Ω, hΩ, hpre⟩ := (pe_isEmbedding hM₁ hM₂).isInducing.isOpen_iff.1
    ((isOpen_interior (s := M₁.emb ⁻¹' c₁.dom)).prod (isOpen_interior (s := M₂.emb ⁻¹' c₂.dom)))
  have hpw₀ : pe M₁ M₂ (p w₀) ∈ Ω := by
    rw [← mem_preimage, hpre]
    exact ⟨(hint w₀ hw₀).1, (hint w₀ hw₀).2.1⟩
  have hcq₀ : cinv c q₀ = pe M₁ M₂ (p w₀) := by
    rw [← hq₀c]
    exact cinv_cmap c (hface w₀ hw₀).1
  have hpreq : cinv c ⁻¹' Ω ∈ 𝓝[cube c.k] q₀ :=
    (continuousOn_cinv c q₀ hq₀).preimage_mem_nhdsWithin
      (hΩ.mem_nhds (by rw [hcq₀]; exact hpw₀))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpreq
  set B : Set (Euc c.k) := cube c.k ∩ closedBall q₀ (r / 2) with hBdef
  have hover : Over c c₁ c₂ B := by
    intro q hq
    have hqΩ : cinv c q ∈ Ω :=
      hball ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hq.2) (by linarith)), hq.1⟩
    obtain ⟨x, hx⟩ := exists_point c hq.1
    have : x ∈ pe M₁ M₂ ⁻¹' Ω := by
      rw [mem_preimage, hx]
      exact hqΩ
    rw [hpre] at this
    exact ⟨x, hx, this.1, this.2⟩
  have hpl := pl_Fq c c₁ c₂ h₁ (O := B) inter_subset_left hover
  set V' := V ∩ ι ⁻¹' ball q₀ (r / 2) with hV'
  have hV'o : IsOpen V' := hVo.inter (isOpen_ball.preimage ι.continuous_of_finiteDimensional)
  have hV'ne : V'.Nonempty :=
    ⟨F w₀, mem_image_of_mem _ hw₀, mem_ball_self (show 0 < r / 2 by linarith)⟩
  have hV'B : ∀ v ∈ V', ι v ∈ cube c.k ∧ ι v ∈ ball q₀ (r / 2) := by
    rintro v ⟨⟨w, hw, rfl⟩, hv⟩
    refine ⟨?_, hv⟩
    rw [← hyι w hw]
    exact cmap_mem_cube c (hface w hw).1
  obtain ⟨v₁, hv₁, ρ, hρ, L, hL⟩ := exists_halfball_affine jc β hβ01 (by linarith : 0 < r / 2) hq₀
    (f := Fq c c₁ c₂ h₁) hpl ι P hPc hPι hιP hιj hV'o hV'ne hV'B
  have hv₁c : ι v₁ ∈ cube c.k := (hV'B v₁ hv₁).1
  set O : Set (Euc c.k) := openCube c.k ∩ ball (ι v₁) ρ with hOdef
  have hOo : IsOpen O := (isOpen_openCube _).inter isOpen_ball
  have hOne : O.Nonempty := by
    have h1 : ι v₁ ∈ closure (openCube c.k) := by
      rw [closure_openCube]
      exact hv₁c
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h1 (ball (ι v₁) ρ) isOpen_ball (mem_ball_self hρ)
    exact ⟨z, hz2, hz1⟩
  have hOover : Over c c₁ c₂ O := fun u hu =>
    hover u (hL u (openCube_subset_cube _ hu.1) hu.2).1
  obtain ⟨H, hH1, hH2, hHW, hHeq⟩ := exists_piece c c₁ c₂ h₁ hOo hOne inter_subset_left hOover
  have hLH : L.linear = H.L.linear := by
    obtain ⟨x, hx⟩ := H.nonempty
    have h0 : L.linear - H.L.linear = 0 := by
      refine linear_eq_zero_of_open H.isOpen hx _ fun u hu => ?_
      have e : ∀ u ∈ H.W, L u = H.L u := fun u hu => by
        rw [← hHeq hu]
        exact ((hL u (openCube_subset_cube _ (hHW hu).1) (hHW hu).2).2).symm
      rw [LinearMap.sub_apply, ← affine_sub, ← affine_sub, e u hu, e x hx, sub_self]
    exact sub_eq_zero.1 h0
  have hdet : LinearMap.det L.linear ≠ 0 := by
    rw [hLH]
    exact H.det_ne hM₁ hM₂
  have hsign : εp.sign c = ε₁.sign c₁ * ε₂.sign c₂ * signOf (LinearMap.det L.linear) := by
    rw [product_sign hM₁ hM₂ ε₁ ε₂ εp hP H]
    unfold Germ.val
    rw [hLH, ← hH1, ← hH2]
  -- the two descriptions of the facet agree
  obtain ⟨w₁, hw₁, hFw₁⟩ := hv₁.1
  set W₂ := W ∩ (fun w => ι (F w)) ⁻¹' ball (ι v₁) ρ with hW₂
  have hW₂o : IsOpen W₂ := hW.inter (isOpen_ball.preimage
    (ι.continuous_of_finiteDimensional.comp F.continuous_of_finiteDimensional))
  have hw₁W₂ : w₁ ∈ W₂ := ⟨hw₁, by
    change ι (F w₁) ∈ ball (ι v₁) ρ
    rw [hFw₁]
    exact mem_ball_self hρ⟩
  have hLΨ : ∀ w ∈ W₂, L (ι (F w)) = Ψ w := by
    intro w hw
    have hq : ι (F w) ∈ cube c.k := by
      rw [← hyι w hw.1]
      exact cmap_mem_cube c (hface w hw.1).1
    have h3 := (hL _ hq hw.2).2
    rw [← h3, ← (hint w hw.1).2.2]
    refine Fq_eq_qmap c c₁ c₂ h₁ ?_
    rw [← hyι w hw.1]
    exact (cinv_cmap c (hface w hw.1).1).symm
  have hlin : L.linear ∘ₗ ι.linear ∘ₗ g = Ψ.linear := by
    have h0 : L.linear ∘ₗ ι.linear ∘ₗ g - Ψ.linear = 0 := by
      refine linear_eq_zero_of_open hW₂o hw₁W₂ _ fun w hw => ?_
      have e : (L.linear ∘ₗ ι.linear ∘ₗ g) (w - w₁) = L (ι (F w)) - L (ι (F w₁)) := by
        rw [affine_sub L, affine_sub ι, affine_sub F, hFlin]
        rfl
      rw [LinearMap.sub_apply, e, hLΨ w hw, hLΨ w₁ hw₁W₂, affine_sub, sub_self]
    exact sub_eq_zero.1 h0
  -- transfer of the facet sign
  set D : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
    (castE hc).toLinearMap ∘ₗ L.linear ∘ₗ (castE hc.symm).toLinearMap with hD
  have hDdet : LinearMap.det D = LinearMap.det L.linear := LinearMap.det_conj L.linear (castE hc)
  have hDA : D ∘ₗ (insL j ∘ₗ g) = (castE hc).toLinearMap ∘ₗ Ψ.linear := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun hlin v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hιlin] at h
    exact congrArg (castE hc) h
  have hΨj : ∀ v, castE hc (Ψ.linear v) j₂ = 0 := by
    have h0 : (LinearMap.funLeft ℝ ℝ (fun _ : Fin 1 => j₂)).comp
        ((castE hc).toLinearMap ∘ₗ Ψ.linear) = 0 := by
      refine linear_eq_zero_of_open hW hw₀ _ fun w hw => ?_
      funext i
      change castE hc (Ψ.linear (w - w₀)) j₂ = 0
      rw [← affine_sub, map_sub, Pi.sub_apply, h₂ w hw, h₂ w₀ hw₀, sub_self]
    exact fun v => congrFun (LinearMap.congr_fun h0 v) 0
  have hDj : ∀ v : Euc (n + 1), v j = 0 → D v j₂ = 0 := by
    intro v hv
    have e : v = (insL j ∘ₗ g) (E.symm (dropL j v)) := by
      change v = insL j (E (E.symm (dropL j v)))
      rw [LinearEquiv.apply_symm_apply, insL_dropL j hv]
    rw [e, ← LinearMap.comp_apply, hDA]
    exact hΨj _
  have hα : D (Pi.single j 1) j₂ ≠ 0 := by
    intro h0
    have hsurj : Function.Surjective D :=
      (LinearMap.equivOfDetNeZero D (by rw [hDdet]; exact hdet)).surjective
    obtain ⟨v, hv⟩ := hsurj (Pi.single j₂ 1)
    have h1 : D v j₂ = 0 := by
      set e1 : Euc (n + 1) := Pi.single j 1 with he1
      have e : v = (v - v j • e1) + v j • e1 := by rw [sub_add_cancel]
      have h2 : (v - v j • e1) j = 0 := by
        rw [Pi.sub_apply, Pi.smul_apply, he1, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self]
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, hDj _ h2, h0, smul_zero, add_zero]
    rw [hv, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hsgn : 0 < D (Pi.single j 1) j₂ * (if b then 1 else -1) * (if b₂ then 1 else -1) := by
    set α := D (Pi.single j 1) j₂ with hαdef
    set σ : ℝ := if b then -1 else 1 with hσ
    set t : ℝ := min (ρ / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    set e : Euc c.k := (castE hc).symm (Pi.single j 1) with he
    set u : Euc c.k := ι v₁ + (t * σ) • e with hu
    have hej : ∀ i : Fin c.k, e i = if i = jc then 1 else 0 := by
      intro i
      change (Pi.single j (1 : ℝ) : Euc (n + 1)) (Fin.cast hc i) = _
      rw [Pi.single_apply]
      have : Fin.cast hc i = j ↔ i = jc := by
        rw [hjc]
        constructor
        · intro h
          rw [← h]
          exact Fin.ext rfl
        · intro h
          rw [h]
          exact Fin.ext rfl
      simp only [this]
    have hui : ∀ i : Fin c.k, u i = if i = jc then β + t * σ else ι v₁ i := by
      intro i
      rw [hu, Pi.add_apply, Pi.smul_apply, hej, smul_eq_mul]
      split_ifs with h
      · rw [h, hιj, mul_one]
      · rw [mul_zero, add_zero]
    have huc : u ∈ cube c.k := by
      have key : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := by
        intro i
        rw [hui]
        split_ifs with h
        · rw [hβ, hσ]
          cases b
          · simp only [Bool.false_eq_true, if_false, zero_add, mul_one]
            exact ⟨ht0.le, by linarith⟩
          · simp only [if_true, mul_neg, mul_one]
            exact ⟨by linarith, by linarith⟩
        · exact ⟨hv₁c.1 i, hv₁c.2 i⟩
      exact ⟨fun i => (key i).1, fun i => (key i).2⟩
    have hub : u ∈ ball (ι v₁) ρ := by
      rw [mem_ball, dist_eq_norm, hu, add_sub_cancel_left]
      have h1 : ‖(t * σ) • e‖ ≤ t := by
        refine (pi_norm_le_iff_of_nonneg ht0.le).2 fun i => ?_
        have hσ1 : ‖σ‖ = 1 := by
          rw [hσ]
          cases b <;> simp
        rw [Pi.smul_apply, smul_eq_mul, hej, norm_mul, norm_mul, Real.norm_of_nonneg ht0.le, hσ1,
          mul_one]
        split_ifs <;> simp [ht0.le]
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hFq := (hL u huc hub).2
    have hcube : castE hc (Fq c c₁ c₂ h₁ u) j₂ ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨x, hx, hx1, hx2⟩ := hover u (hL u huc hub).1
      rw [Fq_eq_qmap c c₁ c₂ h₁ hx]
      have m1 := cmap_mem_cube c₁ (interior_subset (s := M₁.emb ⁻¹' c₁.dom) hx1)
      have m2 := cmap_mem_cube c₂ (interior_subset (s := M₂.emb ⁻¹' c₂.dom) hx2)
      have key : ∀ i : Fin c.k, 0 ≤ qmap c₁ c₂ h₁ x i ∧ qmap c₁ c₂ h₁ x i ≤ 1 := by
        intro i
        change 0 ≤ Fin.append (c₁.map (M₁.emb x.1)) (c₂.map (M₂.emb x.2)) (Fin.cast h₁ i) ∧
          Fin.append (c₁.map (M₁.emb x.1)) (c₂.map (M₂.emb x.2)) (Fin.cast h₁ i) ≤ 1
        refine Fin.addCases (motive := fun k =>
          0 ≤ Fin.append (c₁.map (M₁.emb x.1)) (c₂.map (M₂.emb x.2)) k ∧
            Fin.append (c₁.map (M₁.emb x.1)) (c₂.map (M₂.emb x.2)) k ≤ 1)
          (fun k => ?_) (fun k => ?_) (Fin.cast h₁ i)
        · simp only [Fin.append_left]
          exact ⟨m1.1 k, m1.2 k⟩
        · simp only [Fin.append_right]
          exact ⟨m2.1 k, m2.2 k⟩
      exact key _
    have hbase : castE hc (L (ι v₁)) j₂ = if b₂ then 1 else 0 := by
      have := hLΨ w₁ hw₁W₂
      rw [hFw₁] at this
      rw [this]
      exact h₂ w₁ hw₁
    have hLu : castE hc (L u) j₂ = castE hc (L (ι v₁)) j₂ + t * σ * α := by
      have e1 : L u = L (ι v₁) + (t * σ) • L.linear e := by
        rw [hu, affine_add, map_smul]
      have e2 : castE hc (L.linear e) = D (Pi.single j 1) := rfl
      rw [e1, map_add, map_smul, Pi.add_apply, Pi.smul_apply, e2, smul_eq_mul]
    rw [hFq, hLu, hbase] at hcube
    have hmul : 0 < t * σ * α ∨ t * σ * α < 0 := by
      have : t * σ * α ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ht0.ne' ?_) hα
        rw [hσ]
        cases b <;> norm_num
      exact (lt_or_gt_of_ne this).symm
    have hσσ : (if b then (1 : ℝ) else -1) = -σ := by
      rw [hσ]
      cases b <;> simp
    rw [hσσ]
    cases b₂
    · simp only [Bool.false_eq_true, if_false, zero_add] at hcube ⊢
      have hpos : 0 < t * σ * α := by
        rcases hmul with h | h
        · exact h
        · exact absurd hcube.1 (not_le.2 h)
      have h1 : 0 < σ * α := by
        rw [mul_assoc] at hpos
        exact (pos_iff_pos_of_mul_pos hpos).1 ht0
      have h2 : α * -σ * -1 = σ * α := by ring
      rw [h2]
      exact h1
    · simp only [if_true] at hcube ⊢
      have hneg : t * σ * α < 0 := by
        rcases hmul with h | h
        · exact absurd hcube.2 (not_le.2 (by linarith))
        · exact h
      have h1 : σ * α < 0 := by
        rw [mul_assoc] at hneg
        rcases mul_neg_iff.1 hneg with h | h
        · exact h.2
        · exact absurd h.1 (not_lt.2 ht0.le)
      have h2 : α * -σ * 1 = -(σ * α) := by ring
      rw [h2]
      linarith
  have hgdet : LinearMap.det g ≠ 0 := (LinearEquiv.isUnit_det' E).ne_zero
  have hdrop : dropL j ∘ₗ (insL j ∘ₗ g) = g := by
    refine LinearMap.ext fun v => ?_
    exact dropL_insL j (g v)
  have hT := cone_transfer D j j₂ b b₂ (insL j ∘ₗ g) (fun v => insL_same j (g v)) hDj hsgn
    (by rw [hDdet]; exact hdet) (by rw [hdrop]; exact hgdet)
  rw [hdrop, hDA, hDdet] at hT
  rw [hsign, mul_assoc (ε₁.sign c₁ * ε₂.sign c₂) (facetSign j₂ b₂), hT]
  simp only [mul_assoc]

end ImplicitAtlas.Full.EQ.MFProductOrient

end
