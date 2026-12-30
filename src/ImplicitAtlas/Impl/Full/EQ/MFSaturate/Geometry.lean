import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Product.PL
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance

/-!
# PL facts about a single manifold with cells

The only geometric input of the saturation construction: a face other than the top one has
dimension strictly smaller than that of the cell (by invariance of domain), and the top face is
identified with the cell itself.
-/

open Set Filter Topology

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSat

/-- Restricting the source of a PL map along any map. -/
theorem isPLMap_comp_right {X X' : Type*} {a b : ℕ} {e : X → Euc a} {f : X → Euc b}
    (h : IsPLMap e f) (φ : X' → X) : IsPLMap (fun x => e (φ x)) (fun x => f (φ x)) := by
  obtain ⟨T, hcov, hL⟩ := h
  refine ⟨T, (range_comp_subset_range φ e).trans hcov, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := hL σ hσ
  exact ⟨L, fun x hx => hL (φ x) hx⟩

theorem closedFace_top {M : PLCellsData} (hM : M.IsPLCells) : M.closedFace M.top = univ :=
  eq_univ_of_forall fun _ => hM.2.2.2.1 _

theorem isCompactPolyhedron_carrier {M : PLCellsData} (hM : M.IsPLCells) :
    IsCompactPolyhedron (range M.emb) := by
  have h := (hM.2.2.2.2 M.top).2.2.1.1
  rwa [closedFace_top hM, image_univ] at h

theorem isPLMap_emb {M : PLCellsData} (hM : M.IsPLCells) : IsPLMap M.emb M.emb := by
  obtain ⟨T, hT⟩ := isCompactPolyhedron_carrier hM
  exact ⟨T, hT.le, fun σ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩

theorem isFaceIdentification_top {M : PLCellsData} (hM : M.IsPLCells) :
    IsFaceIdentification M M M.top (fun x => x) (fun t => t) := by
  refine ⟨fun _ _ h => h, range_id.trans (closedFace_top hM).symm, ⟨?_, ?_⟩,
    fun _ => rfl, fun _ => rfl, isPLMap_emb hM, id, fun _ => rfl,
    isPLMap_comp_right (isPLMap_emb hM) Subtype.val⟩
  · exact
      { toFun := fun t => ⟨t, hM.2.2.2.1 t⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  · exact fun _ => rfl

/-- Near any point of a PL manifold there is a point of the open cube of a ball chart. -/
theorem exists_open_cube_point {N d : ℕ} {A : Set (Euc N)} (hA : IsPLManifold d A) {a : Euc N}
    (ha : a ∈ A) {O : Set (Euc N)} (hO : IsOpen O) (haO : a ∈ O) :
    ∃ B : Set (Euc N), B ⊆ A ∧ IsPLBall d B ∧
      ∃ (E : PLEquiv (Subtype.val : B → Euc N) (Subtype.val : cube d → Euc d)) (z : cube d),
        (∀ i, 0 < z.1 i ∧ z.1 i < 1) ∧ (E.toEquiv.symm z).1 ∈ O ∧
          B ∈ 𝓝[A] (E.toEquiv.symm z).1 := by
  obtain ⟨B, hBA, hBn, hB⟩ := hA.2 a ha
  obtain ⟨E⟩ := hB.2
  have haB : a ∈ B := mem_of_mem_nhdsWithin ha hBn
  obtain ⟨V, hVo, haV, hVB⟩ := mem_nhdsWithin.1 hBn
  have hc : Continuous fun z : cube d => (E.toEquiv.symm z).1 :=
    MFWellPosed.Product.PL.IsPLMap.continuous_induced E.pl_symm
  obtain ⟨W, hWo, hW⟩ : ∃ W : Set (Euc d), IsOpen W ∧
      (Subtype.val : cube d → Euc d) ⁻¹' W = (fun z => (E.toEquiv.symm z).1) ⁻¹' (V ∩ O) :=
    isOpen_induced_iff.1 ((hVo.inter hO).preimage hc)
  set z0 : cube d := E.toEquiv ⟨a, haB⟩ with hz0
  have hz0W : z0.1 ∈ W := by
    have : z0 ∈ (Subtype.val : cube d → Euc d) ⁻¹' W := by
      rw [hW, mem_preimage, hz0, Equiv.symm_apply_apply]
      exact ⟨haV, haO⟩
    exact this
  set γ : ℝ → Euc d := fun t i => (1 - t) * z0.1 i + t / 2 with hγ
  have hγc : Continuous γ := by
    rw [hγ]
    exact continuous_pi fun i => ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.div_const 2)
  have h0 : (0 : ℝ) ∈ γ ⁻¹' W := by
    have : γ 0 = z0.1 := by
      funext i
      simp [hγ]
    rw [mem_preimage, this]
    exact hz0W
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hWo.preimage hγc) 0 h0
  set t : ℝ := min (ε / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have htW : γ t ∈ W := by
    refine hsub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hopen : ∀ i, 0 < γ t i ∧ γ t i < 1 := by
    intro i
    have h1 : 0 ≤ z0.1 i := z0.2.1 i
    have h2 : z0.1 i ≤ 1 := z0.2.2 i
    have h3 : 0 ≤ (1 - t) * z0.1 i := mul_nonneg (by linarith) h1
    have h4 : (1 - t) * z0.1 i ≤ (1 - t) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    simp only [hγ]
    constructor <;> linarith
  have hcube : γ t ∈ cube d := ⟨fun i => (hopen i).1.le, fun i => (hopen i).2.le⟩
  have hy : (⟨γ t, hcube⟩ : cube d) ∈ (fun z => (E.toEquiv.symm z).1) ⁻¹' (V ∩ O) := by
    rw [← hW]
    exact htW
  exact ⟨B, hBA, hB, E, ⟨γ t, hcube⟩, hopen, hy.2,
    mem_nhdsWithin.2 ⟨V, hVo, hy.1, hVB⟩⟩

/-- A stratum other than the top one has smaller dimension. -/
theorem dim_lt_topDim {M : PLCellsData} (hM : M.IsPLCells) {s : M.S} (hs : s ≠ M.top) :
    M.dim s < M.topDim := by
  by_contra hlt
  have hnd : M.dim M.top ≤ M.dim s := not_lt.1 hlt
  have hA : IsPLManifold (M.dim s) (M.emb '' M.closedFace s) := (hM.2.2.2.2 s).2.2.1
  have hK : IsPLManifold (M.dim M.top) (M.emb '' M.closedFace M.top) :=
    (hM.2.2.2.2 M.top).2.2.1
  have hAK : M.emb '' M.closedFace s ⊆ M.emb '' M.closedFace M.top := by
    rw [closedFace_top hM]
    exact image_subset _ (subset_univ _)
  obtain ⟨a, ha⟩ := (hM.2.2.2.2 s).1.nonempty
  obtain ⟨B, hBA, -, E, z, hz, -, -⟩ := exists_open_cube_point hA ha isOpen_univ (mem_univ _)
  set y : Euc M.amb := (E.toEquiv.symm z).1 with hy
  have hyB : y ∈ B := (E.toEquiv.symm z).2
  have hyK : y ∈ M.emb '' M.closedFace M.top := hAK (hBA hyB)
  obtain ⟨C, -, hCn, hC⟩ := hK.2 y hyK
  obtain ⟨E'⟩ := hC.2
  obtain ⟨O', hO', hyO', hOC⟩ := mem_nhdsWithin.1 hCn
  -- the two charts, extended by zero
  classical
  let ψ : Euc (M.dim s) → Euc M.amb := fun w =>
    if h : w ∈ cube (M.dim s) then (E.toEquiv.symm ⟨w, h⟩).1 else 0
  let χ : Euc M.amb → Euc (M.dim M.top) := fun v =>
    if h : v ∈ C then (E'.toEquiv ⟨v, h⟩).1 else 0
  have hcE : Continuous fun w : cube (M.dim s) => (E.toEquiv.symm w).1 :=
    MFWellPosed.Product.PL.IsPLMap.continuous_induced E.pl_symm
  have hcE' : Continuous fun v : C => (E'.toEquiv v).1 :=
    MFWellPosed.Product.PL.IsPLMap.continuous_induced E'.pl
  set Q : Set (Euc (M.dim s)) := univ.pi fun _ => Ioo (0 : ℝ) 1 with hQ
  have hQo : IsOpen Q := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hQc : Q ⊆ cube (M.dim s) := fun w hw =>
    ⟨fun i => (hw i (mem_univ i)).1.le, fun i => (hw i (mem_univ i)).2.le⟩
  have hψ : ContinuousOn ψ Q := by
    rw [continuousOn_iff_continuous_restrict]
    have : Q.restrict ψ = fun w : Q => (E.toEquiv.symm (inclusion hQc w)).1 := by
      funext w
      simp only [restrict_apply, ψ, dif_pos (hQc w.2), inclusion]
    rw [this]
    exact hcE.comp (continuous_inclusion hQc)
  set W : Set (Euc (M.dim s)) := Q ∩ ψ ⁻¹' O' with hW
  have hWo : IsOpen W := hψ.isOpen_inter_preimage hQo hO'
  have hψB : ∀ w ∈ W, ψ w ∈ B := by
    intro w hw
    have h : w ∈ cube (M.dim s) := hQc hw.1
    have : ψ w = (E.toEquiv.symm ⟨w, h⟩).1 := by simp only [ψ, dif_pos h]
    rw [this]
    exact (E.toEquiv.symm ⟨w, h⟩).2
  have hψC : MapsTo ψ W C := fun w hw =>
    hOC ⟨hw.2, hAK (hBA (hψB w hw))⟩
  have hχ : ContinuousOn χ C := by
    rw [continuousOn_iff_continuous_restrict]
    have : C.restrict χ = fun v : C => (E'.toEquiv v).1 := by
      funext v
      simp only [restrict_apply, χ, dif_pos v.2, Subtype.coe_eta]
    rw [this]
    exact hcE'
  have hχi : InjOn χ C := by
    intro v hv v' hv' h
    have h1 : χ v = (E'.toEquiv ⟨v, hv⟩).1 := by simp only [χ, dif_pos hv]
    have h2 : χ v' = (E'.toEquiv ⟨v', hv'⟩).1 := by simp only [χ, dif_pos hv']
    rw [h1, h2] at h
    exact congrArg Subtype.val (E'.toEquiv.injective (Subtype.ext h))
  have hψi : InjOn ψ W := by
    intro w hw w' hw' h
    have h1 : ψ w = (E.toEquiv.symm ⟨w, hQc hw.1⟩).1 := by simp only [ψ, dif_pos (hQc hw.1)]
    have h2 : ψ w' = (E.toEquiv.symm ⟨w', hQc hw'.1⟩).1 := by
      simp only [ψ, dif_pos (hQc hw'.1)]
    rw [h1, h2] at h
    exact congrArg Subtype.val (E.toEquiv.symm.injective (Subtype.ext h))
  -- invariance of domain, after padding with zeros
  let ι : Euc (M.dim M.top) → Euc (M.dim s) := fun v i =>
    if h : i.val < M.dim M.top then v ⟨i.val, h⟩ else 0
  have hιc : Continuous ι := by
    refine continuous_pi fun i => ?_
    by_cases h : i.val < M.dim M.top
    · simp only [ι, dif_pos h]
      exact continuous_apply _
    · simp only [ι, dif_neg h]
      exact continuous_const
  have hιi : Function.Injective ι := by
    intro v v' h
    funext j
    have hj : j.val < M.dim s := lt_of_lt_of_le j.2 hnd
    have := congrFun h ⟨j.val, hj⟩
    simpa only [ι, dif_pos j.2] using this
  set g : Euc (M.dim s) → Euc (M.dim M.top) := fun w => χ (ψ w) with hg
  have hgc : ContinuousOn g W := hχ.comp (hψ.mono inter_subset_left) hψC
  have hgi : InjOn g W := fun w hw w' hw' h => hψi hw hw' (hχi (hψC hw) (hψC hw') h)
  have hopen : IsOpen (g '' W) := by
    have h1 : IsOpen ((fun w => ι (g w)) '' W) :=
      ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.isOpen_image_of_injOn hWo _
        (hιc.comp_continuousOn hgc) (fun w hw w' hw' h => hgi hw hw' (hιi h))
    have h2 : g '' W = ι ⁻¹' ((fun w => ι (g w)) '' W) := by
      rw [← image_image ι g W, preimage_image_eq _ hιi]
    rw [h2]
    exact h1.preimage hιc
  have hzW : z.1 ∈ W := by
    refine ⟨fun i _ => ⟨(hz i).1, (hz i).2⟩, ?_⟩
    have : ψ z.1 = y := by simp only [ψ, dif_pos z.2, Subtype.coe_eta, hy]
    rw [mem_preimage, this]
    exact hyO'
  obtain ⟨P, hPo, hP⟩ : ∃ P : Set (Euc M.amb), IsOpen P ∧
      (Subtype.val : C → Euc M.amb) ⁻¹' P = (fun v => (E'.toEquiv v).1) ⁻¹' (g '' W) :=
    isOpen_induced_iff.1 (hopen.preimage hcE')
  have hyC : y ∈ C := hOC ⟨hyO', hyK⟩
  have hyP : y ∈ P := by
    have : (⟨y, hyC⟩ : C) ∈ (Subtype.val : C → Euc M.amb) ⁻¹' P := by
      rw [hP]
      refine ⟨z.1, hzW, ?_⟩
      have h1 : ψ z.1 = y := by simp only [ψ, dif_pos z.2, Subtype.coe_eta, hy]
      simp only [hg, h1, χ, dif_pos hyC]
    exact this
  have hsub : ∀ v ∈ P ∩ O', v ∈ M.emb '' M.closedFace M.top → v ∈ M.emb '' M.closedFace s := by
    intro v hv hvK
    have hvC : v ∈ C := hOC ⟨hv.2, hvK⟩
    have : (⟨v, hvC⟩ : C) ∈ (fun v => (E'.toEquiv v).1) ⁻¹' (g '' W) := by
      rw [← hP]
      exact hv.1
    obtain ⟨w, hw, hwv⟩ := this
    have h1 : χ v = (E'.toEquiv ⟨v, hvC⟩).1 := by simp only [χ, dif_pos hvC]
    have h2 : ψ w = v := hχi (hψC hw) hvC (hwv.trans h1.symm)
    exact h2 ▸ hBA (hψB w hw)
  obtain ⟨B', hB'K, hB', E'', z', hz', hy', hB'n⟩ :=
    exists_open_cube_point hK hyK (hPo.inter hO') ⟨hyP, hyO'⟩
  obtain ⟨x, hx, hxy⟩ := hsub _ hy' (hB'K (E''.toEquiv.symm z').2)
  have hxB : M.emb x ∈ B' := hxy.symm ▸ (E''.toEquiv.symm z').2
  have hint : IsPLInteriorPoint (M.dim M.top) (M.emb '' M.closedFace M.top) (M.emb x) := by
    refine ⟨B', hB'K, hxy.symm ▸ hB'n, hB', hxB, E'', ?_⟩
    have : E''.toEquiv ⟨M.emb x, hxB⟩ = z' := by
      rw [← E''.toEquiv.apply_symm_apply z']
      exact congrArg E''.toEquiv (Subtype.ext hxy)
    rw [this]
    exact hz'
  have htop : M.strat x = M.top :=
    ((hM.2.2.2.2 M.top).2.2.2 x).1 ⟨hM.2.2.2.1 _, hint⟩
  exact hs (le_antisymm (hM.2.2.2.1 s) (htop ▸ hx))

end ImplicitAtlas.Full.EQ.MFSat
