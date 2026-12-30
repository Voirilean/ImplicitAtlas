import ImplicitAtlas.Impl.Full.EQ.MFOtherFacet.Basic

/-!
# The other facet through a codimension-two face

Pardon §8.7.1, Definitions 8.7.2–8.7.3 and footnote 27 use that a flag of two successive facets
has exactly one other intermediate facet. The paper gives no proof at this step; the argument here
is our own. At a point of the codimension-two stratum the boundary of the manifold has Euclidean
coordinates of dimension `n - 1`. If only one facet contained the face, those coordinates would
map into that facet, making the point interior to it. Two facets carry radial collars over the
face which glue to a continuous injection of an open subset of `ℝ^{n-1}` into the boundary, so
their union is a neighbourhood in the boundary and no third facet fits.
-/

noncomputable section

open Set Filter Topology Metric Classical

namespace ImplicitAtlas.Full.EQ.MFSquare.OtherFacetProof

open MFWellPosed.Product MFWellPosed.Face
open ImplicitAtlas.Impl.Full.MC.SameDimensionOpen (isOpen_image_of_injOn)

variable {M : PLCellsData}

/-- A facet containing `u`, parametrized by a radial collar over a chart of `u`. The collar
parameter is the absolute value of the zeroth coordinate. -/
theorem exists_collar (hM : M.IsPLCells) {u t : M.S} (hut : u ≤ t) (hne : u ≠ t) {d : ℕ}
    (ht : M.dim t = d + 1) {x : M.space} (hx : M.strat x = u) (z : Euc d → M.space)
    {Wa : Set (Euc d)} (hWa : IsOpen Wa) {a : Euc d} (ha : a ∈ Wa) (hza : z a = x)
    (hz : ContinuousOn z Wa) (hzinj : InjOn z Wa) (hzu : ∀ w ∈ Wa, M.strat (z w) = u) :
    ∃ (E : Euc (d + 1) → M.space) (D : Set (Euc (d + 1))) (U : Set M.space),
      IsOpen D ∧ insL 0 a ∈ D ∧ IsOpen U ∧ x ∈ U ∧ ContinuousOn E D ∧
      (∀ v ∈ D, dropL 0 v ∈ Wa) ∧
      (∀ v ∈ D, v 0 = 0 → E v = z (dropL 0 v)) ∧
      (∀ v ∈ D, E v ∈ U → v 0 ≠ 0 → M.strat (E v) = t) ∧
      (∀ v ∈ D, ∀ v' ∈ D, E v = E v' → |v 0| = |v' 0| ∧ dropL 0 v = dropL 0 v') := by
  have : Nonempty M.space := ⟨x⟩
  have hxt : x ∈ M.closedFace t := by
    change M.strat x ≤ t
    rw [hx]
    exact hut
  obtain ⟨c, Ω, hΩ, hxΩ, hsub⟩ := exists_faceChart hM t hxt
  have hc : c.k = d + 1 := (face_chart_k hM c).trans ht
  have hemb : Continuous M.emb := (emb_isEmbedding hM).continuous
  have hWb : IsOpen (Wa ∩ (fun w => M.emb (z w)) ⁻¹' Ω) :=
    (hemb.comp_continuousOn hz).isOpen_inter_preimage hWa hΩ
  have hzt : ∀ w ∈ Wa, z w ∈ M.closedFace t := fun w hw => by
    change M.strat (z w) ≤ t
    rw [hzu w hw]
    exact hut
  have hzdom : ∀ w ∈ Wa ∩ (fun w => M.emb (z w)) ⁻¹' Ω, M.emb (z w) ∈ c.dom := fun w hw =>
    hsub ⟨hw.2, mem_image_of_mem _ (hzt w hw.1)⟩
  let q : Euc d → Euc (d + 1) := fun w => cc c hc (M.emb (z w))
  have hq : ∀ w ∈ Wa ∩ (fun w => M.emb (z w)) ⁻¹' Ω, ‖q w - mid (d + 1)‖ = 1 / 2 := by
    intro w hw
    have hcube := cc_mem_cube c hc (hzdom w hw)
    have hnot : q w ∉ openCube (d + 1) := by
      intro h
      have h1 := (openCube_iff hM c hc (hzt w hw.1)
        (mem_nhdsWithin.2 ⟨Ω, hΩ, hw.2, hsub⟩)).1 h
      rw [hzu w hw.1] at h1
      exact hne h1
    exact le_antisymm ((mem_cube_iff_norm _).1 hcube)
      (not_lt.1 fun h => hnot ((mem_openCube_iff_norm _).2 h))
  have hqc : ContinuousOn q (Wa ∩ (fun w => M.emb (z w)) ⁻¹' Ω) :=
    (continuousOn_cc c hc).comp (hemb.comp_continuousOn (hz.mono inter_subset_left)) hzdom
  let D : Set (Euc (d + 1)) :=
    dropL 0 ⁻¹' (Wa ∩ (fun w => M.emb (z w)) ⁻¹' Ω) ∩ {v | |v 0| < 1}
  have hdrop : Continuous (dropL (n := d) 0) := (dropL 0).continuous_of_finiteDimensional
  have hD : IsOpen D :=
    (hWb.preimage hdrop).inter (isOpen_lt (continuous_apply 0).abs continuous_const)
  let K : Euc (d + 1) → Euc (d + 1) := fun v => push |v 0| (q (dropL 0 v))
  have hKn : ∀ v ∈ D, ‖K v - mid (d + 1)‖ = (1 - |v 0|) / 2 := fun v hv =>
    norm_push (hq _ hv.1) (le_of_lt hv.2)
  have hK : ∀ v ∈ D, K v ∈ cube (d + 1) := fun v hv => by
    refine (mem_cube_iff_norm _).2 ?_
    rw [hKn v hv]
    linarith [abs_nonneg (v 0)]
  have hKc : ContinuousOn K D := by
    refine continuousOn_const.add (ContinuousOn.smul ?_ (ContinuousOn.sub ?_ continuousOn_const))
    · exact (continuous_const.sub (continuous_apply 0).abs).continuousOn
    · exact hqc.comp hdrop.continuousOn (fun v hv => hv.1)
  let E : Euc (d + 1) → M.space := fun v => Function.invFun M.emb (ci c hc (K v))
  have hE : ∀ v ∈ D, M.emb (E v) = ci c hc (K v) ∧ E v ∈ M.closedFace t := by
    intro v hv
    obtain ⟨y, hy, e⟩ := c.dom_subset (ci_mem_dom c hc (hK v hv))
    have h1 : M.emb (E v) = ci c hc (K v) := Function.invFun_eq ⟨y, e⟩
    refine ⟨h1, ?_⟩
    rwa [hM.1 (h1.trans e.symm)]
  refine ⟨E, D, M.emb ⁻¹' Ω, hD, ?_, hΩ.preimage hemb, hxΩ, ?_, fun v hv => hv.1.1, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change dropL 0 (insL 0 a) ∈ Wa ∩ (fun w => M.emb (z w)) ⁻¹' Ω
      rw [dropL_insL]
      refine ⟨ha, ?_⟩
      change M.emb (z a) ∈ Ω
      rw [hza]
      exact hxΩ
    · change |insL 0 a 0| < 1
      rw [insL_same]
      norm_num
  · exact continuousOn_of_emb hM
      ((continuousOn_ci c hc).comp hKc hK) (fun v hv => (hE v hv).1)
  · intro v hv h0
    refine hM.1 ((hE v hv).1.trans ?_)
    have e : K v = q (dropL 0 v) := by
      change push |v 0| (q (dropL 0 v)) = _
      rw [h0, abs_zero, push_zero]
    rw [e]
    exact ci_cc c hc (hzdom _ hv.1)
  · intro v hv hU h0
    refine (openCube_iff hM c hc (hE v hv).2 (mem_nhdsWithin.2 ⟨Ω, hΩ, hU, hsub⟩)).1 ?_
    rw [(hE v hv).1, cc_ci c hc (hK v hv), mem_openCube_iff_norm, hKn v hv]
    have := abs_pos.2 h0
    linarith
  · intro v hv v' hv' he
    have h1 := congrArg M.emb he
    rw [(hE v hv).1, (hE v' hv').1] at h1
    have h2 := congrArg (cc c hc) h1
    rw [cc_ci c hc (hK v hv), cc_ci c hc (hK v' hv')] at h2
    obtain ⟨h3, h4⟩ := push_inj (hq _ hv.1) (hq _ hv'.1) hv.2 hv'.2 h2
    refine ⟨h3, hzinj hv.1.1 hv'.1.1 (hM.1 ?_)⟩
    have h5 := congrArg (ci c hc) h4
    simpa only [q, ci_cc c hc (hzdom _ hv.1), ci_cc c hc (hzdom _ hv'.1)] using h5

end ImplicitAtlas.Full.EQ.MFSquare.OtherFacetProof

namespace ImplicitAtlas.Full.EQ.MFSquare

open MFWellPosed.Product MFWellPosed.Face OtherFacetProof
open ImplicitAtlas.Impl.Full.MC.SameDimensionOpen (isOpen_image_of_injOn)

/-- A flag of two successive facets has a unique other intermediate facet. -/
theorem otherFacet : OtherFacet := by
  intro M hM u s hu hs hus
  obtain ⟨x, hx⟩ := exists_strat hM u
  have : Nonempty M.space := ⟨x⟩
  have huT : u ≠ M.top := by
    rintro rfl
    unfold PLCellsData.topDim at hu
    omega
  have hxT : x ∈ M.closedFace M.top := hM.2.2.2.1 _
  have hemb : Continuous M.emb := (emb_isEmbedding hM).continuous
  -- the top chart at `x`
  obtain ⟨c, Ω, hΩ, hxΩ, hsub⟩ := exists_faceChart hM M.top hxT
  have hk : c.k = M.dim u + 2 := (face_chart_k hM c).trans hu.symm
  have htop : ∀ y : M.space, y ∈ M.closedFace M.top := fun y => hM.2.2.2.1 _
  have hnhd : ∀ y : M.space, M.emb y ∈ Ω → c.dom ∈ 𝓝[M.emb '' M.closedFace M.top] M.emb y :=
    fun y hy => mem_nhdsWithin.2 ⟨Ω, hΩ, hy, hsub⟩
  have hdom : ∀ y : M.space, M.emb y ∈ Ω → M.emb y ∈ c.dom := fun y hy =>
    hsub ⟨hy, mem_image_of_mem _ (htop y)⟩
  have hsphere : ∀ y : M.space, M.emb y ∈ Ω → M.strat y ≠ M.top →
      ‖cc c hk (M.emb y) - mid (M.dim u + 2)‖ = 1 / 2 := by
    intro y hy hne
    refine le_antisymm ((mem_cube_iff_norm _).1 (cc_mem_cube c hk (hdom y hy)))
      (not_lt.1 fun h => hne ?_)
    exact (openCube_iff hM c hk (htop y) (hnhd y hy)).1 ((mem_openCube_iff_norm _).2 h)
  -- a facet of the cube through the image of `x`
  have hp : cc c hk (M.emb x) ∉ openCube (M.dim u + 2) := fun h =>
    huT (hx.symm.trans ((openCube_iff hM c hk hxT (hnhd x hxΩ)).1 h))
  obtain ⟨j, hj⟩ : ∃ j, cc c hk (M.emb x) j ∉ Ioo (0 : ℝ) 1 := by
    by_contra h
    exact hp fun i _ => not_not.1 fun hi => h ⟨i, hi⟩
  set σ : ℝ := cc c hk (M.emb x) j - 1 / 2 with hσdef
  have hσ : σ ≠ 0 := by
    intro h
    refine hj ?_
    have h1 : cc c hk (M.emb x) j = 1 / 2 := sub_eq_zero.1 (hσdef.symm.trans h)
    rw [h1]
    norm_num
  -- radial coordinates of the boundary near `x`
  let β : Euc (M.dim u + 1) → M.space := fun w =>
    Function.invFun M.emb (ci c hk (radial j σ w))
  have hcube : ∀ w, radial j σ w ∈ cube (M.dim u + 2) := fun w =>
    (mem_cube_iff_norm _).2 (norm_radial (n := M.dim u + 1) hσ w).le
  have hβ : ∀ w, M.emb (β w) = ci c hk (radial j σ w) := by
    intro w
    obtain ⟨y, -, e⟩ := c.dom_subset (ci_mem_dom c hk (hcube w))
    exact Function.invFun_eq ⟨y, e⟩
  have hβc : Continuous β := by
    rw [continuous_iff_continuousOn_univ]
    exact continuousOn_of_emb hM ((continuousOn_ci c hk).comp
      (continuous_radial hσ).continuousOn (fun w _ => hcube w)) (fun w _ => hβ w)
  have hβi : Function.Injective β := by
    intro w w' h
    have h1 := congrArg M.emb h
    rw [hβ, hβ] at h1
    have h2 := congrArg (cc c hk) h1
    rw [cc_ci c hk (hcube w), cc_ci c hk (hcube w')] at h2
    exact radial_injective hσ h2
  have hN₁ : IsOpen (M.emb ⁻¹' Ω) := hΩ.preimage hemb
  have hcc : ContinuousOn (fun y => cc c hk (M.emb y)) (M.emb ⁻¹' Ω) :=
    (continuousOn_cc c hk).comp hemb.continuousOn hdom
  let N : Set M.space :=
    M.emb ⁻¹' Ω ∩ (fun y => σ * (cc c hk (M.emb y) j - 1 / 2)) ⁻¹' Ioi 0
  have hN : IsOpen N :=
    (continuousOn_const.mul (((continuous_apply j).comp_continuousOn hcc).sub
      continuousOn_const)).isOpen_inter_preimage hN₁ isOpen_Ioi
  have hpos : 0 < σ * (cc c hk (M.emb x) j - 1 / 2) := mul_self_pos.2 hσ
  have hxN : x ∈ N := ⟨hxΩ, hpos⟩
  have hβtop : ∀ w, β w ∈ N → M.strat (β w) ≠ M.top := by
    intro w hw h
    have h1 := (openCube_iff hM c hk (htop (β w)) (hnhd _ hw.1)).2 h
    rw [hβ, cc_ci c hk (hcube w), mem_openCube_iff_norm,
      norm_radial (n := M.dim u + 1) hσ w] at h1
    exact lt_irrefl _ h1
  have hβflat : ∀ y ∈ N, M.strat y ≠ M.top → β (flat j σ (cc c hk (M.emb y))) = y := by
    intro y hy hne
    refine hM.1 ((hβ _).trans ?_)
    rw [radial_flat (n := M.dim u + 1) (hsphere y hy.1 hne) hy.2]
    exact ci_cc c hk (hdom y hy.1)
  set w₀ := flat j σ (cc c hk (M.emb x)) with hw₀
  have hβw₀ : β w₀ = x := hβflat x hxN (by rw [hx]; exact huT)
  -- existence
  have hex : ∃ r : M.S, r ≠ s ∧ M.dim r + 1 = M.topDim ∧ u ≤ r := by
    by_contra hno
    have hW : IsOpen (β ⁻¹' (N ∩ {y | u ≤ M.strat y})) := (hN.inter (hM.2.2.1 u)).preimage hβc
    have h0 : w₀ ∈ β ⁻¹' (N ∩ {y | u ≤ M.strat y}) := by
      change β w₀ ∈ N ∩ {y | u ≤ M.strat y}
      rw [hβw₀]
      exact ⟨hxN, hx.ge⟩
    have hmem : ∀ w ∈ β ⁻¹' (N ∩ {y | u ≤ M.strat y}), β w ∈ M.closedFace s := by
      intro w hw
      change M.strat (β w) ≤ s
      rcases strat_cases hM hu hw.2 (hβtop w hw.1) with h | h
      · rw [h]
        exact hus
      · by_cases e : M.strat (β w) = s
        · exact e.le
        · exact absurd ⟨_, e, h, hw.2⟩ hno
    have key := face_domain hM hW h0 β hβc.continuousOn hβi.injOn hmem (by omega)
    have h1 := key.2
    rw [hβw₀, hx] at h1
    subst h1
    omega
  obtain ⟨r, hrs, hr, hur⟩ := hex
  refine ⟨r, ⟨hrs, hr, hur⟩, ?_⟩
  rintro r' ⟨hr's, hr', hur'⟩
  by_contra hne
  -- a chart of `u` at `x`
  have hxu : x ∈ M.closedFace u := hx.le
  obtain ⟨cu, Ωu, hΩu, hxΩu, hsubu⟩ := exists_faceChart hM u hxu
  have hku : cu.k = M.dim u := face_chart_k hM cu
  have hnhdu : cu.dom ∈ 𝓝[M.emb '' M.closedFace u] M.emb x :=
    mem_nhdsWithin.2 ⟨Ωu, hΩu, hxΩu, hsubu⟩
  have hxdomu : M.emb x ∈ cu.dom := hsubu ⟨hxΩu, mem_image_of_mem _ hxu⟩
  set a := cc cu hku (M.emb x) with hadef
  have haI : a ∈ openCube (M.dim u) := (openCube_iff hM cu hku hxu hnhdu).2 hx
  let z : Euc (M.dim u) → M.space := fun w => Function.invFun M.emb (ci cu hku w)
  have hzp : ∀ w ∈ openCube (M.dim u), M.emb (z w) = ci cu hku w ∧ z w ∈ M.closedFace u := by
    intro w hw
    obtain ⟨y, hy, e⟩ := cu.dom_subset (ci_mem_dom cu hku (openCube_subset_cube _ hw))
    have h1 : M.emb (z w) = ci cu hku w := Function.invFun_eq ⟨y, e⟩
    refine ⟨h1, ?_⟩
    rwa [hM.1 (h1.trans e.symm)]
  let Wa : Set (Euc (M.dim u)) := openCube (M.dim u) ∩ ci cu hku ⁻¹' Ωu
  have hWa : IsOpen Wa :=
    ((continuousOn_ci cu hku).mono (openCube_subset_cube _)).isOpen_inter_preimage
      (isOpen_openCube _) hΩu
  have haW : a ∈ Wa := by
    refine ⟨haI, ?_⟩
    change ci cu hku a ∈ Ωu
    rw [hadef, ci_cc cu hku hxdomu]
    exact hxΩu
  have hza : z a = x := hM.1 ((hzp a haI).1.trans (ci_cc cu hku hxdomu))
  have hzc : ContinuousOn z Wa :=
    continuousOn_of_emb hM ((continuousOn_ci cu hku).mono
      (inter_subset_left.trans (openCube_subset_cube _))) (fun w hw => (hzp w hw.1).1)
  have hzi : InjOn z Wa := by
    intro w hw w' hw' he
    have h1 := congrArg M.emb he
    rw [(hzp w hw.1).1, (hzp w' hw'.1).1] at h1
    have h2 := congrArg (cc cu hku) h1
    rwa [cc_ci cu hku (openCube_subset_cube _ hw.1),
      cc_ci cu hku (openCube_subset_cube _ hw'.1)] at h2
  have hzu : ∀ w ∈ Wa, M.strat (z w) = u := by
    intro w hw
    have hmemb : M.emb (z w) ∈ Ωu := by
      rw [(hzp w hw.1).1]
      exact hw.2
    refine (openCube_iff hM cu hku (hzp w hw.1).2
      (mem_nhdsWithin.2 ⟨Ωu, hΩu, hmemb, hsubu⟩)).1 ?_
    rw [(hzp w hw.1).1, cc_ci cu hku (openCube_subset_cube _ hw.1)]
    exact hw.1
  -- the two collars and their union
  have hur_ne : u ≠ r := by
    rintro rfl
    omega
  have hus_ne : u ≠ s := by
    rintro rfl
    omega
  obtain ⟨Er, Dr, Ur, hDr, hDr₀, hUr, hxUr, hErc, hErW, hEr0, hErt, hEri⟩ :=
    exists_collar hM hur hur_ne (by omega : M.dim r = M.dim u + 1) hx z hWa haW hza hzc hzi hzu
  obtain ⟨Es, Ds, Us, hDs, hDs₀, hUs, hxUs, hEsc, -, hEs0, hEst, hEsi⟩ :=
    exists_collar hM hus hus_ne (by omega : M.dim s = M.dim u + 1) hx z hWa haW hza hzc hzi hzu
  let F : Euc (M.dim u + 1) → M.space := fun v => if 0 ≤ v 0 then Er v else Es v
  have hFr : ∀ v, 0 ≤ v 0 → F v = Er v := fun v h => if_pos h
  have hFs : ∀ v ∈ Dr ∩ Ds, v 0 ≤ 0 → F v = Es v := by
    intro v hv h
    rcases h.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · rw [hFr v h.ge, hEr0 v hv.1 h, hEs0 v hv.2 h]
  have hFc : ContinuousOn F (Dr ∩ Ds) := by
    refine ContinuousOn.if (fun v hv => ?_) (hErc.mono (inter_subset_left.trans inter_subset_left))
      (hEsc.mono (inter_subset_left.trans inter_subset_right))
    have h0 : (0 : ℝ) = v 0 :=
      frontier_le_subset_eq continuous_const (continuous_apply 0) hv.2
    rw [hEr0 v hv.1.1 h0.symm, hEs0 v hv.1.2 h0.symm]
  let T : Set M.space := Ur ∩ Us ∩ N ∩ {y | u ≤ M.strat y}
  have hT : IsOpen T := ((hUr.inter hUs).inter hN).inter (hM.2.2.1 u)
  have hxT' : x ∈ T := ⟨⟨⟨hxUr, hxUs⟩, hxN⟩, hx.ge⟩
  let W : Set (Euc (M.dim u + 1)) := Dr ∩ Ds ∩ F ⁻¹' T
  have hW : IsOpen W := hFc.isOpen_inter_preimage (hDr.inter hDs) hT
  have hFstrat : ∀ v ∈ W, (v 0 = 0 ∧ M.strat (F v) = u) ∨ (0 < v 0 ∧ M.strat (F v) = r) ∨
      (v 0 < 0 ∧ M.strat (F v) = s) := by
    intro v hv
    rcases lt_trichotomy (v 0) 0 with h | h | h
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      have e := hFs v hv.1 h.le
      have hmemb : Es v ∈ Us := e ▸ hv.2.1.1.2
      rw [e]
      exact hEst v hv.1.2 hmemb h.ne
    · refine Or.inl ⟨h, ?_⟩
      rw [hFr v h.ge, hEr0 v hv.1.1 h]
      exact hzu _ (hErW v hv.1.1)
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      have e := hFr v h.le
      have hmemb : Er v ∈ Ur := e ▸ hv.2.1.1.1
      rw [e]
      exact hErt v hv.1.1 hmemb h.ne'
  have hFi : InjOn F W := by
    intro v hv v' hv' he
    have key : v 0 = v' 0 ∧ dropL 0 v = dropL 0 v' := by
      have hst : M.strat (F v) = M.strat (F v') := by rw [he]
      rcases hFstrat v hv with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;>
        rcases hFstrat v' hv' with ⟨h', k'⟩ | ⟨h', k'⟩ | ⟨h', k'⟩ <;>
        rw [k, k'] at hst
      · rw [hFr v h.ge, hFr v' h'.ge] at he
        exact ⟨h.trans h'.symm, (hEri v hv.1.1 v' hv'.1.1 he).2⟩
      · exact absurd hst hur_ne
      · exact absurd hst hus_ne
      · exact absurd hst.symm hur_ne
      · rw [hFr v h.le, hFr v' h'.le] at he
        obtain ⟨h1, h2⟩ := hEri v hv.1.1 v' hv'.1.1 he
        rw [abs_of_pos h, abs_of_pos h'] at h1
        exact ⟨h1, h2⟩
      · exact absurd hst hrs
      · exact absurd hst.symm hus_ne
      · exact absurd hst.symm hrs
      · rw [hFs v hv.1 h.le, hFs v' hv'.1 h'.le] at he
        obtain ⟨h1, h2⟩ := hEsi v hv.1.2 v' hv'.1.2 he
        rw [abs_of_neg h, abs_of_neg h', neg_inj] at h1
        exact ⟨h1, h2⟩
    funext i
    rcases Fin.eq_self_or_eq_succAbove 0 i with rfl | ⟨k, rfl⟩
    · exact key.1
    · have h := congrFun key.2 k
      rwa [dropL_apply, dropL_apply] at h
  have hFtop : ∀ v ∈ W, M.strat (F v) ≠ M.top := by
    intro v hv h
    rcases hFstrat v hv with ⟨-, k⟩ | ⟨-, k⟩ | ⟨-, k⟩ <;> rw [k] at h
    · exact huT h
    · rw [h] at hr
      unfold PLCellsData.topDim at hr
      omega
    · rw [h] at hs
      unfold PLCellsData.topDim at hs
      omega
  -- the union of the collars is a neighbourhood in the boundary
  let G : Euc (M.dim u + 1) → Euc (M.dim u + 1) := fun v => flat j σ (cc c hk (M.emb (F v)))
  have hflatc : ContinuousOn (fun y => flat j σ (cc c hk (M.emb y))) N := by
    have hcN : ContinuousOn (fun y => cc c hk (M.emb y)) N := hcc.mono inter_subset_left
    refine ContinuousOn.smul (continuousOn_const.div
      (((continuous_apply j).comp_continuousOn hcN).sub continuousOn_const) fun y hy => ?_)
      ((dropL j).continuous_of_finiteDimensional.comp_continuousOn
        (hcN.sub continuousOn_const))
    intro h
    have h1 : 0 < σ * (cc c hk (M.emb y) j - 1 / 2) := hy.2
    have h2 : cc c hk (M.emb y) j - 1 / 2 = 0 := h
    rw [h2, mul_zero] at h1
    exact lt_irrefl _ h1
  have hFN : ∀ v ∈ W, F v ∈ N := fun v hv => hv.2.1.2
  have hGc : ContinuousOn G W := hflatc.comp (hFc.mono inter_subset_left) hFN
  have hflat_eq : ∀ y ∈ N, ∀ y' ∈ N, M.strat y ≠ M.top → M.strat y' ≠ M.top →
      flat j σ (cc c hk (M.emb y)) = flat j σ (cc c hk (M.emb y')) → y = y' := by
    intro y hy y' hy' ht ht' h
    rw [← hβflat y hy ht, ← hβflat y' hy' ht', h]
  have hGi : InjOn G W := fun v hv v' hv' h =>
    hFi hv hv' (hflat_eq _ (hFN v hv) _ (hFN v' hv') (hFtop v hv) (hFtop v' hv') h)
  have hO := isOpen_image_of_injOn hW G hGc hGi
  have hv₀0 : insL (0 : Fin (M.dim u + 1)) a 0 = 0 := insL_same _ _
  have hFv₀ : F (insL 0 a) = x := by
    rw [hFr _ hv₀0.ge, hEr0 _ hDr₀ hv₀0, dropL_insL, hza]
  have hv₀ : insL 0 a ∈ W := by
    refine ⟨⟨hDr₀, hDs₀⟩, ?_⟩
    change F (insL 0 a) ∈ T
    rw [hFv₀]
    exact hxT'
  have hx' : x ∈ N ∩ (fun y => flat j σ (cc c hk (M.emb y))) ⁻¹' (G '' W) :=
    ⟨hxN, insL 0 a, hv₀, by simp only [G, hFv₀]⟩
  have hxr' : x ∈ M.closedFace r' := by
    change M.strat x ≤ r'
    rw [hx]
    exact hur'
  obtain ⟨y, hy, hyr'⟩ :=
    exists_strat_near hM r' hxr' (hflatc.isOpen_inter_preimage hN hO) hx'
  obtain ⟨v, hv, hvy⟩ := hy.2
  have hyT : M.strat y ≠ M.top := by
    intro h
    rw [hyr'] at h
    rw [h] at hr'
    unfold PLCellsData.topDim at hr'
    omega
  have e : F v = y := hflat_eq _ (hFN v hv) _ hy.1 (hFtop v hv) hyT hvy
  have hst := hFstrat v hv
  rw [e, hyr'] at hst
  rcases hst with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · rw [h] at hr'
    omega
  · exact hne h
  · exact hr's h

end ImplicitAtlas.Full.EQ.MFSquare

end
