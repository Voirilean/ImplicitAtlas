import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.AN.GluingChart.Ball
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.RadialChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.SourceProduct

/-!
# Proof of `XT3_GW_REG_CHART` (`Neck.Conclude`, Pardon B.12)

From `s.Input`, `s.Right`, `s.Iteration`, `s.Image`, and `CoversNeighborhoods`:
1. Applies `AN.gluingChart_of_hypotheses'` to obtain `AN.projectedChart`.
2. Uses `SourceProduct.index_dim_nonneg` and `SourceProduct.sourceProductStructure_of_index`
   to prove `0 ≤ m` and `Glued S π x d m.toNat`.
3. Shrinks the gluing chart neighborhood to a ball in `AN.GWChartParameters a b`
   where the nodal criterion holds, transports it onto any small presentation
   `e : ↥S ≃ₜ Y`, and applies `RadialChart.ballHomeomorph` and
   `RadialChart.codimensionTwo_of_homeomorph` to prove `NormalAt`.
-/

noncomputable section
open Set Topology Filter
open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.RadialChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.SourceProduct

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.Basic

/-- Main target theorem (`XT3_GW_REG_CHART`): Pardon B.12 projected gluing chart
and simultaneous normal-crossing coordinates on every small presentation. -/
theorem proved : Neck.Conclude := by
  intro B _ Z _ _ _ s S H π x d m hInput T _ _ hImg hCover
  have hIdx : s.Index d m := hInput.2.2.2.2.2.2.2.2.1
  have hRead : s.Readout S H π x := hInput.2.2.2.2.2.2.2.2.2.1
  haveI : FiniteDimensional ℝ s.K := hIdx.1
  haveI : ProperSpace s.K := FiniteDimensional.proper ℝ s.K
  haveI : T2Space s.Y := hRead.2.2.1
  have hsU_open : IsOpen s.U := hRead.1
  rcases hImg with ⟨hG0_actual, hCont, hInj, hInto, hComm, hH⟩
  let G : s.Q → s.Y := s.gluedMap T
  -- Step 1: `0 ≤ m` and `d + m.toNat = 2 * s.nodes + (s.stratum + finrank ℝ s.K)`
  obtain ⟨hm_nonneg, hdim_sum⟩ := index_dim_nonneg hIdx
  -- Step 2: `AN.projectedChart` via `AN.gluingChart_of_hypotheses'`
  have hHyp' : AN.GluingChartHypotheses' G 0 (s.actual ⁻¹' S)
      (fun q => s.proj q.2) (π ∘ s.actual) :=
    ⟨hCont, hInj, hCover, hInto, hComm⟩
  have hProj : AN.projectedChart G 0 (G 0) (s.actual ⁻¹' S)
      (fun q => s.proj q.2) (π ∘ s.actual) :=
    AN.gluingChart_of_hypotheses' hHyp'
  have hxU : x ∈ s.U := by
    rw [← hG0_actual]
    exact (s.e.symm (G 0)).property
  have hG0_eq : G 0 = s.e ⟨x, hxU⟩ := by
    apply s.e.symm.injective
    apply Subtype.ext
    rw [s.e.symm_apply_apply]
    exact hG0_actual
  -- Step 3: `Glued S π x d m.toNat`
  have hGlued : Glued S π x d m.toNat := by
    refine ⟨s.U, hsU_open, hxU, s.Y, inferInstance, s.e, s.Q, inferInstance, G, 0,
      fun q => s.proj q.2, ?_, sourceProductStructure_of_index hIdx⟩
    rw [← hG0_eq]
    exact hProj
  refine ⟨hm_nonneg, hGlued, ?_⟩
  -- Step 4: `NormalAt` on any small presentation `e : ↥S ≃ₜ Y`
  intro hxS Y _ e
  let a : ℕ := s.nodes
  let b : ℕ := s.stratum + Module.finrank ℝ s.K
  have hab : 2 * a + b = d + m.toNat := by dsimp [a, b]; omega
  refine ⟨a, b, hab, ?_⟩
  -- Unpack `hProj`
  rcases hProj with ⟨_, U₀, hU₀_open, h0U₀, hGU₀_open, hGU₀_sub, _, e₀, he₀⟩
  -- Intersect `U₀` with an open neighborhood `V_H` where the nodal criterion `hH` holds
  obtain ⟨V_H, hVH_sub, hVH_open, h0VH⟩ := mem_nhds_iff.mp hH
  let W₀ : Set s.Q := U₀ ∩ V_H
  have hW₀_open : IsOpen W₀ := hU₀_open.inter hVH_open
  have h0W₀ : (0 : s.Q) ∈ W₀ := ⟨h0U₀, h0VH⟩
  -- Map `s.Q` linearly to `AN.GWChartParameters a b` preserving the `Fin a → ℂ` coordinates
  let ψ : s.Q ≃L[ℝ] AN.GWChartParameters a b := gwChartEquivOfIndex hIdx
  have hψW₀_open : IsOpen (ψ '' W₀) := ψ.toHomeomorph.isOpenMap W₀ hW₀_open
  have h0ψW₀ : (0 : AN.GWChartParameters a b) ∈ ψ '' W₀ := ⟨0, h0W₀, map_zero ψ⟩
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hψW₀_open 0 h0ψW₀
  let B_r : Set (AN.GWChartParameters a b) := Metric.ball 0 r
  let W₁ : Set s.Q := ψ ⁻¹' B_r
  have hW₁_open : IsOpen W₁ := Metric.isOpen_ball.preimage ψ.continuous
  have hW₁_sub_W₀ : W₁ ⊆ W₀ := by
    intro q hq
    obtain ⟨q', hq'W₀, hq'eq⟩ := hball_sub hq
    have : q' = q := ψ.injective hq'eq
    rwa [← this]
  have hW₁_sub_U₀ : W₁ ⊆ U₀ := hW₁_sub_W₀.trans inter_subset_left
  have h0W₁ : (0 : s.Q) ∈ W₁ := by
    change ψ 0 ∈ Metric.ball 0 r
    rw [map_zero]
    exact Metric.mem_ball_self hr
  -- Image `G '' W₁` is open in `s.Y` and contained in `s.actual ⁻¹' S`
  have hGW₁_open_Y : IsOpen (G '' W₁) := by
    let W₁_sub : Set ↥U₀ := ((↑) : ↥U₀ → s.Q) ⁻¹' W₁
    have hW₁_sub_open : IsOpen W₁_sub := hW₁_open.preimage continuous_subtype_val
    have himg_open_sub : IsOpen (e₀ '' W₁_sub) := e₀.isOpenMap W₁_sub hW₁_sub_open
    have himg_eq : ((↑) : ↥(G '' U₀) → s.Y) '' (e₀ '' W₁_sub) = G '' W₁ := by
      ext y
      constructor
      · rintro ⟨_, ⟨⟨q, hqU₀⟩, hqW₁, rfl⟩, rfl⟩
        exact ⟨q, hqW₁, (he₀ ⟨q, hqU₀⟩).symm⟩
      · rintro ⟨q, hqW₁, rfl⟩
        refine ⟨e₀ ⟨q, hW₁_sub_U₀ hqW₁⟩, ⟨⟨q, hW₁_sub_U₀ hqW₁⟩, hqW₁, rfl⟩, he₀ ⟨q, hW₁_sub_U₀ hqW₁⟩⟩
    rw [← himg_eq]
    exact hGU₀_open.isOpenMap_subtype_val _ himg_open_sub
  have hGW₁_sub_S : G '' W₁ ⊆ s.actual ⁻¹' S := (image_mono hW₁_sub_U₀).trans hGU₀_sub
  -- Push `G '' W₁` to an open subset `V_B ⊆ S` of `B`, then to `V_S ⊆ ↥S`, then `U ⊆ Y`
  let V_B : Set B := s.actual '' (G '' W₁)
  have hVB_open : IsOpen V_B := by
    have h1 : IsOpen (s.e.symm '' (G '' W₁)) := s.e.symm.isOpenMap _ hGW₁_open_Y
    have h2 : ((↑) : ↥s.U → B) '' (s.e.symm '' (G '' W₁)) = V_B := by
      ext b; simp [V_B, Family.actual, image_image]
    rw [← h2]
    exact hsU_open.isOpenMap_subtype_val _ h1
  have hVB_sub_S : V_B ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact hGW₁_sub_S hy
  let V_S : Set ↥S := ((↑) : ↥S → B) ⁻¹' V_B
  have hVS_open : IsOpen V_S := hVB_open.preimage continuous_subtype_val
  let U : Set Y := e '' V_S
  have hU_open : IsOpen U := e.isOpenMap V_S hVS_open
  have hx_mem_VB : x ∈ V_B := ⟨G 0, ⟨0, h0W₁, rfl⟩, hG0_actual⟩
  have hy_mem_U : e ⟨x, hxS⟩ ∈ U := ⟨⟨x, hxS⟩, hx_mem_VB, rfl⟩
  -- Build the homeomorphism `h_W₁_to_U : ↥W₁ ≃ₜ ↥U` explicitly via `G`, `s.actual`, and `e`
  have hW₁_to_U_mem : ∀ q : ↥W₁, e ⟨s.actual (G q.val), hGW₁_sub_S ⟨q.val, q.property, rfl⟩⟩ ∈ U :=
    fun q => ⟨⟨s.actual (G q.val), hGW₁_sub_S ⟨q.val, q.property, rfl⟩⟩,
      ⟨G q.val, ⟨q.val, q.property, rfl⟩, rfl⟩, rfl⟩
  have hU_mem_sU : ∀ u : ↥U, (e.symm u.val).val ∈ s.U := by
    intro u
    rcases u.property with ⟨t, ⟨y, _, hty⟩, htu⟩
    have hts : e.symm u.val = t := by rw [← htu, e.symm_apply_apply]
    rw [hts, ← hty]
    exact (s.e.symm y).property
  have hU_to_GW₁ : ∀ u : ↥U, s.e ⟨(e.symm u.val).val, hU_mem_sU u⟩ ∈ G '' W₁ := by
    intro u
    rcases u.property with ⟨t, ⟨y, hy, hty⟩, htu⟩
    have hts : e.symm u.val = t := by rw [← htu, e.symm_apply_apply]
    have hsub : (⟨(e.symm u.val).val, hU_mem_sU u⟩ : ↥s.U) = s.e.symm y := by
      apply Subtype.ext; dsimp only; rw [hts]; exact hty.symm
    rw [hsub, s.e.apply_symm_apply]
    exact hy
  let toU : ↥W₁ → ↥U := fun q =>
    ⟨e ⟨s.actual (G q.val), hGW₁_sub_S ⟨q.val, q.property, rfl⟩⟩, hW₁_to_U_mem q⟩
  let fromU : ↥U → ↥W₁ := fun u =>
    let y : ↥(G '' U₀) := ⟨s.e ⟨(e.symm u.val).val, hU_mem_sU u⟩,
      image_mono hW₁_sub_U₀ (hU_to_GW₁ u)⟩
    ⟨(e₀.symm y).val, by
      obtain ⟨q, hqW₁, hqy⟩ := hU_to_GW₁ u
      have heq : e₀ ⟨q, hW₁_sub_U₀ hqW₁⟩ = y := Subtype.ext (by rw [he₀]; exact hqy)
      have hsym : e₀.symm y = ⟨q, hW₁_sub_U₀ hqW₁⟩ := by rw [← heq, e₀.symm_apply_apply]
      rw [hsym]; exact hqW₁⟩
  have htoU_cont : Continuous toU := by
    refine Continuous.subtype_mk ?_ _
    refine e.continuous.comp (Continuous.subtype_mk ?_ _)
    have hG_W₁ : Continuous (fun q : ↥W₁ => G q.val) := by
      have : (fun q : ↥W₁ => G q.val) = fun q : ↥W₁ => (e₀ ⟨q.val, hW₁_sub_U₀ q.property⟩).val := by
        funext q; exact (he₀ ⟨q.val, hW₁_sub_U₀ q.property⟩).symm
      rw [this]
      exact continuous_subtype_val.comp (e₀.continuous.comp (continuous_subtype_val.subtype_mk _))
    exact continuous_subtype_val.comp (s.e.symm.continuous.comp hG_W₁)
  have hfromU_cont : Continuous fromU := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtype_val.comp (e₀.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    refine s.e.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)
  let h_W₁_to_U : ↥W₁ ≃ₜ ↥U :=
    { toFun := toU
      invFun := fromU
      left_inv := fun q => by
        apply Subtype.ext
        have h1 : e.symm (toU q).val = ⟨s.actual (G q.val), hGW₁_sub_S ⟨q.val, q.property, rfl⟩⟩ :=
          e.symm_apply_apply _
        have h2 : s.e ⟨(e.symm (toU q).val).val, hU_mem_sU (toU q)⟩ = G q.val := by
          have : (⟨(e.symm (toU q).val).val, hU_mem_sU (toU q)⟩ : ↥s.U) = s.e.symm (G q.val) := by
            apply Subtype.ext; dsimp only; rw [h1]; rfl
          rw [this, s.e.apply_symm_apply]
        have h3 : (⟨s.e ⟨(e.symm (toU q).val).val, hU_mem_sU (toU q)⟩,
            image_mono hW₁_sub_U₀ (hU_to_GW₁ (toU q))⟩ : ↥(G '' U₀)) =
            e₀ ⟨q.val, hW₁_sub_U₀ q.property⟩ := by
          apply Subtype.ext; rw [he₀]; exact h2
        change (e₀.symm ⟨s.e ⟨(e.symm (toU q).val).val, hU_mem_sU (toU q)⟩,
            image_mono hW₁_sub_U₀ (hU_to_GW₁ (toU q))⟩).val = q.val
        rw [h3, e₀.symm_apply_apply]
      right_inv := fun u => by
        apply Subtype.ext
        change e ⟨s.actual (G (fromU u).val), hGW₁_sub_S ⟨(fromU u).val, (fromU u).property, rfl⟩⟩ = u.val
        have hG_from : G (fromU u).val = s.e ⟨(e.symm u.val).val, hU_mem_sU u⟩ := by
          let y : ↥(G '' U₀) := ⟨s.e ⟨(e.symm u.val).val, hU_mem_sU u⟩,
            image_mono hW₁_sub_U₀ (hU_to_GW₁ u)⟩
          have h := he₀ (e₀.symm y)
          rw [e₀.apply_symm_apply] at h
          exact h.symm
        have hact : s.actual (G (fromU u).val) = (e.symm u.val).val := by
          rw [hG_from]
          change (s.e.symm (s.e ⟨(e.symm u.val).val, hU_mem_sU u⟩)).val = (e.symm u.val).val
          rw [s.e.symm_apply_apply]
        have hsub : (⟨s.actual (G (fromU u).val),
            hGW₁_sub_S ⟨(fromU u).val, (fromU u).property, rfl⟩⟩ : ↥S) = e.symm u.val :=
          Subtype.ext hact
        rw [hsub, e.apply_symm_apply]
      continuous_toFun := htoU_cont
      continuous_invFun := hfromU_cont }
  -- Compose `h_W₁_to_U.symm`, `ψ` restricted to `W₁ → B_r`, and `ballHomeomorph hr`
  let h_W₁_to_Br : ↥W₁ ≃ₜ ↥B_r :=
    { toFun := fun q => ⟨ψ q.val, q.property⟩
      invFun := fun w => ⟨ψ.symm w.val, by change ψ (ψ.symm w.val) ∈ B_r; rw [ψ.apply_symm_apply]; exact w.property⟩
      left_inv := fun q => Subtype.ext (ψ.symm_apply_apply q.val)
      right_inv := fun w => Subtype.ext (ψ.apply_symm_apply w.val)
      continuous_toFun := (ψ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun w => by change ψ (ψ.symm w.val) ∈ B_r; rw [ψ.apply_symm_apply]; exact w.property) }
  let e' : ↥U ≃ₜ AN.GWChartParameters a b :=
    h_W₁_to_U.symm.trans (h_W₁_to_Br.trans (ballHomeomorph hr))
  refine ⟨U, hU_open, hy_mem_U, e', ?_, ?_, ?_⟩
  · -- `e' ⟨e ⟨x, hxS⟩, hy_mem_U⟩ = 0`
    have h0_toU : h_W₁_to_U ⟨0, h0W₁⟩ = ⟨e ⟨x, hxS⟩, hy_mem_U⟩ := by
      apply Subtype.ext
      change e ⟨s.actual (G 0), _⟩ = e ⟨x, hxS⟩
      congr 1; exact Subtype.ext hG0_actual
    have h0_symm : h_W₁_to_U.symm ⟨e ⟨x, hxS⟩, hy_mem_U⟩ = ⟨0, h0W₁⟩ := by
      rw [← h0_toU, h_W₁_to_U.symm_apply_apply]
    change ballHomeomorph hr (h_W₁_to_Br (h_W₁_to_U.symm ⟨e ⟨x, hxS⟩, hy_mem_U⟩)) = 0
    rw [h0_symm]
    have hBr0 : h_W₁_to_Br ⟨0, h0W₁⟩ = ⟨0, Metric.mem_ball_self hr⟩ :=
      Subtype.ext (map_zero ψ)
    rw [hBr0, ballHomeomorph_zero hr]
  · -- Smooth-locus correspondence `t.val ∈ e '' {t | t.val ∈ H} ↔ ∀ i, (e' t).1 i ≠ 0`
    intro t
    let q : ↥W₁ := h_W₁_to_U.symm t
    have ht_eq : t = h_W₁_to_U q := (h_W₁_to_U.apply_symm_apply t).symm
    have hq_VH : q.val ∈ V_H := (hW₁_sub_W₀ q.property).2
    have hH_iff : s.actual (G q.val) ∈ H ↔ ∀ i, q.val.1.1 i ≠ 0 := hVH_sub hq_VH
    have ht_mem : t.val ∈ e '' {u : ↥S | u.val ∈ H} ↔ s.actual (G q.val) ∈ H := by
      rw [ht_eq]
      change e ⟨s.actual (G q.val), _⟩ ∈ e '' {u : ↥S | u.val ∈ H} ↔ _
      constructor
      · rintro ⟨u, huH, hueq⟩
        have hval : u.val = s.actual (G q.val) := congrArg Subtype.val (e.injective hueq)
        exact hval ▸ huH
      · intro hH_q
        exact ⟨⟨s.actual (G q.val), hGW₁_sub_S ⟨q.val, q.property, rfl⟩⟩, hH_q, rfl⟩
    rw [ht_mem, hH_iff]
    refine forall_congr' fun i => ?_
    change q.val.1.1 i ≠ 0 ↔ (ballHomeomorph hr (h_W₁_to_Br q)).1 i ≠ 0
    rw [not_iff_not, ballHomeomorph_fst_eq_zero_iff hr]
    change q.val.1.1 i = 0 ↔ (ψ q.val).1 i = 0
    rw [gwChartEquivOfIndex_fst]
  · -- Codimension two for each nodal coordinate `i : Fin a`
    intro i
    exact codimensionTwo_of_homeomorph hab e' i

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.Basic
