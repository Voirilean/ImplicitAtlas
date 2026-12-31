import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.ImplicitC2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.CoreFieldEval
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.DivisorChart

/-!
# Uniform `C²` Moving Marked Point Parameterization (`UniformMovingPoints`)

Assembles `DivisorChart`, `CoreFieldEval`, and `ImplicitC2` to prove
`ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff.UniformMovingPoints` (Pardon B.8.2).
-/

noncomputable section

open scoped Topology ContDiff
open Set Metric Filter ContinuousLinearMap
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic

set_option maxHeartbeats 800000

section Helpers

private lemma pos_fold_min {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    0 < s.fold min (1 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact lt_min (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fold_min_le_of_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    s.fold min (1 : ℝ) f ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.not_mem_empty i)
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi')

/-- Chain-rule `C²` derivative bounds for `Φ (ξ, z) = Ψ (z, E (ξ, z))` on an open product ball. -/
private lemma comp_graph_c2_bounds
    {X Y F Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ψ : Y × F → Z} {E : X × Y → F}
    {U : Set (X × Y)} {V : Set (Y × F)}
    {M₁ M₂ G₁ G₂ C_x C_y : ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hC_x : 0 ≤ C_x) (hC_y : 0 ≤ C_y)
    (hΨ : ContDiffOn ℝ 2 Ψ V)
    (hE : ContDiffOn ℝ 2 E U)
    (hmaps : ∀ q ∈ U, (q.2, E q) ∈ V)
    (hΨ1 : ∀ t ∈ V, ‖fderiv ℝ Ψ t‖ ≤ M₁)
    (hΨ2 : ∀ t ∈ V, ‖iteratedFDeriv ℝ 2 Ψ t‖ ≤ M₂)
    (hEx : ∀ q ∈ U, ‖partialX E q‖ ≤ C_x)
    (hEy : ∀ q ∈ U, ‖partialY E q‖ ≤ C_y)
    (hE1 : ∀ q ∈ U, ‖fderiv ℝ E q‖ ≤ G₁)
    (h1G₁ : 1 ≤ G₁)
    (hE2 : ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 E q‖ ≤ G₂) :
    let G : X × Y → Y × F := fun q => (q.2, E q)
    let Φ : X × Y → Z := fun q => Ψ (G q)
    ContDiffOn ℝ 2 Φ U ∧
    (∀ q ∈ U,
      partialY Φ q = partialX Ψ (G q) + (partialY Ψ (G q)).comp (partialY E q) ∧
      ‖partialX Φ q‖ ≤ M₁ * C_x ∧
      ‖iteratedFDeriv ℝ 2 Φ q‖ ≤ M₂ * G₁ ^ 2 + M₁ * G₂) := by
  intro G Φ
  have hG_c2 : ContDiffOn ℝ 2 G U := contDiffOn_snd.prod hE
  have hΦ_c2 : ContDiffOn ℝ 2 Φ U := hΨ.comp hG_c2 hmaps
  refine ⟨hΦ_c2, fun q hq => ?_⟩
  have hGq : G q ∈ V := hmaps q hq
  have hE_diff : DifferentiableAt ℝ E q :=
    (hE.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hq)
  have hG_diff : DifferentiableAt ℝ G q :=
    differentiableAt_snd.prod hE_diff
  have hΨ_diff : DifferentiableAt ℝ Ψ (G q) :=
    (hΨ.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hGq)
  have hG_fderiv : fderiv ℝ G q =
      (ContinuousLinearMap.snd ℝ X Y).prod (fderiv ℝ E q) :=
    (hasFDerivAt_snd.prod hE_diff.hasFDerivAt).fderiv
  have hΦ_fderiv : fderiv ℝ Φ q = (fderiv ℝ Ψ (G q)).comp (fderiv ℝ G q) :=
    (hΨ_diff.hasFDerivAt.comp q hG_diff.hasFDerivAt).fderiv
  -- 1. Formula for `partialY Φ q`
  have hpy : partialY Φ q = partialX Ψ (G q) + (partialY Ψ (G q)).comp (partialY E q) := by
    ext dy
    simp only [partialX, partialY, hΦ_fderiv, hG_fderiv, comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_snd']
    have hsplit : (dy, fderiv ℝ E q (0, dy)) = (dy, (0 : F)) + ((0 : Y), fderiv ℝ E q (0, dy)) := by
      ext <;> simp
    rw [hsplit, map_add]
  -- 2. Bound on `‖partialX Φ q‖`
  have hinr_le : ‖ContinuousLinearMap.inr ℝ Y F‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun y => by simp [Prod.norm_def]
  have hpx : ‖partialX Φ q‖ ≤ M₁ * C_x := by
    have hpx_eq : partialX Φ q = (partialY Ψ (G q)).comp (partialX E q) := by
      ext dx
      simp [partialX, partialY, hΦ_fderiv, hG_fderiv]
    rw [hpx_eq]
    calc ‖(partialY Ψ (G q)).comp (partialX E q)‖
        ≤ ‖partialY Ψ (G q)‖ * ‖partialX E q‖ := opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ Ψ (G q)‖ * ‖partialX E q‖ := by
          gcongr
          calc ‖partialY Ψ (G q)‖
              ≤ ‖fderiv ℝ Ψ (G q)‖ * ‖ContinuousLinearMap.inr ℝ Y F‖ := opNorm_comp_le _ _
            _ ≤ ‖fderiv ℝ Ψ (G q)‖ * 1 := by gcongr
            _ = ‖fderiv ℝ Ψ (G q)‖ := mul_one _
      _ ≤ M₁ * C_x := by gcongr; exact hΨ1 _ hGq; exact hEx q hq
  -- 3. Bound on `‖iteratedFDeriv ℝ 2 Φ q‖`
  have hG_norm : ‖fderiv ℝ G q‖ ≤ G₁ := by
    rw [hG_fderiv]
    refine opNorm_le_bound _ hG₁ fun v => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
    rw [Prod.norm_def]
    exact max_le ((norm_snd_le v).trans (by nlinarith [norm_nonneg v]))
      ((le_opNorm _ v).trans (by gcongr; exact hE1 q hq))
  have hG2_norm : ‖fderiv ℝ (fderiv ℝ G) q‖ ≤ G₂ := by
    have hfeq : fderiv ℝ G =ᶠ[𝓝 q]
        fun p => (ContinuousLinearMap.snd ℝ X Y).prod (fderiv ℝ E p) := by
      filter_upwards [hU.mem_nhds hq] with p hp
      have hp_diff : DifferentiableAt ℝ E p :=
        (hE.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)
      exact (hasFDerivAt_snd.prod hp_diff.hasFDerivAt).fderiv
    rw [hfeq.fderiv_eq]
    have hE'_diff : DifferentiableAt ℝ (fderiv ℝ E) q :=
      ((hE.fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds hq)
    let prodCLM : (X × Y →L[ℝ] F) →L[ℝ] (X × Y →L[ℝ] Y × F) :=
      (ContinuousLinearMap.inr ℝ Y F).compL ℝ (X × Y) F (Y × F)
    have hprod_eq : (fun p => (ContinuousLinearMap.snd ℝ X Y).prod (fderiv ℝ E p)) =
        fun p => (ContinuousLinearMap.inl ℝ Y F).comp (ContinuousLinearMap.snd ℝ X Y) +
          prodCLM (fderiv ℝ E p) := by
      funext p; ext v <;> simp [prodCLM]
    rw [hprod_eq]
    have hhas : HasFDerivAt
        (fun p => (ContinuousLinearMap.inl ℝ Y F).comp (ContinuousLinearMap.snd ℝ X Y) +
          prodCLM (fderiv ℝ E p))
        (prodCLM.comp (fderiv ℝ (fderiv ℝ E) q)) q := by
      simpa using (hasFDerivAt_const _ q).add (prodCLM.hasFDerivAt.comp q hE'_diff.hasFDerivAt)
    rw [hhas.fderiv]
    calc ‖prodCLM.comp (fderiv ℝ (fderiv ℝ E) q)‖
        ≤ ‖prodCLM‖ * ‖fderiv ℝ (fderiv ℝ E) q‖ := opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ E) q‖ := by
          gcongr
          refine opNorm_le_bound _ zero_le_one fun L => ?_
          rw [one_mul]
          calc ‖(ContinuousLinearMap.inr ℝ Y F).comp L‖
              ≤ ‖ContinuousLinearMap.inr ℝ Y F‖ * ‖L‖ := opNorm_comp_le _ _
            _ ≤ 1 * ‖L‖ := by gcongr
            _ = ‖L‖ := one_mul _
      _ = ‖iteratedFDeriv ℝ 2 E q‖ := by rw [one_mul, ← norm_iteratedFDeriv_two_eq]
      _ ≤ G₂ := hE2 q hq
  have hΦ2 : ‖iteratedFDeriv ℝ 2 Φ q‖ ≤ M₂ * G₁ ^ 2 + M₁ * G₂ := by
    rw [norm_iteratedFDeriv_two_eq]
    have hfeq : fderiv ℝ Φ =ᶠ[𝓝 q] fun p => (fderiv ℝ Ψ (G p)).comp (fderiv ℝ G p) := by
      filter_upwards [hU.mem_nhds hq] with p hp
      have hp_E : DifferentiableAt ℝ E p :=
        (hE.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hp)
      have hp_G : DifferentiableAt ℝ G p := differentiableAt_snd.prod hp_E
      have hp_Ψ : DifferentiableAt ℝ Ψ (G p) :=
        (hΨ.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds (hmaps p hp))
      exact (hp_Ψ.hasFDerivAt.comp p hp_G.hasFDerivAt).fderiv
    rw [hfeq.fderiv_eq]
    have hΨ'_diff : DifferentiableAt ℝ (fderiv ℝ Ψ) (G q) :=
      ((hΨ.fderiv_of_isOpen (m := 1) hV (by norm_num)).differentiableOn (by norm_num)).differentiableAt
        (hV.mem_nhds hGq)
    have hG'_diff : DifferentiableAt ℝ (fderiv ℝ G) q :=
      ((hG_c2.fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds hq)
    have hcomp_has :=
      (ContinuousLinearMap.compL ℝ (X × Y) (Y × F) Z).isBoundedBilinearMap.hasFDerivAt
        (fderiv ℝ Ψ (G q), fderiv ℝ G q)
    have hpair_has :=
      (hΨ'_diff.hasFDerivAt.comp q hG_diff.hasFDerivAt).prod hG'_diff.hasFDerivAt
    have hcomp_has' := HasFDerivAt.comp q hcomp_has hpair_has
    have hcomp_eq : fderiv ℝ (fun p => (fderiv ℝ Ψ (G p)).comp (fderiv ℝ G p)) q =
        ((ContinuousLinearMap.compL ℝ (X × Y) (Y × F) Z).isBoundedBilinearMap.deriv
          (fderiv ℝ Ψ (G q), fderiv ℝ G q)).comp
          (((fderiv ℝ (fderiv ℝ Ψ) (G q)).comp (fderiv ℝ G q)).prod (fderiv ℝ (fderiv ℝ G) q)) := by
      have hfun : (fun p => (fderiv ℝ Ψ (G p)).comp (fderiv ℝ G p)) =
          (fun p : (Y × F →L[ℝ] Z) × (X × Y →L[ℝ] Y × F) =>
            ContinuousLinearMap.compL ℝ (X × Y) (Y × F) Z p.1 p.2) ∘
          (fun x => ((fderiv ℝ Ψ ∘ G) x, fderiv ℝ G x)) := by
        funext p; rfl
      rw [hfun]
      exact hcomp_has'.fderiv
    rw [hcomp_eq]
    refine opNorm_le_bound _ (by positivity) fun v₁ => ?_
    refine opNorm_le_bound _ (by positivity) fun v₂ => ?_
    simp only [comp_apply, ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, add_apply]
    have ht1 : ‖fderiv ℝ (fderiv ℝ Ψ) (G q) (fderiv ℝ G q v₁) (fderiv ℝ G q v₂)‖ ≤
        M₂ * G₁ ^ 2 * ‖v₁‖ * ‖v₂‖ := by
      have hΨ2' : ‖fderiv ℝ (fderiv ℝ Ψ) (G q)‖ ≤ M₂ := by
        rw [← norm_iteratedFDeriv_two_eq]; exact hΨ2 _ hGq
      calc ‖fderiv ℝ (fderiv ℝ Ψ) (G q) (fderiv ℝ G q v₁) (fderiv ℝ G q v₂)‖
          ≤ ‖fderiv ℝ (fderiv ℝ Ψ) (G q) (fderiv ℝ G q v₁)‖ * ‖fderiv ℝ G q v₂‖ := le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ Ψ) (G q)‖ * ‖fderiv ℝ G q v₁‖) * ‖fderiv ℝ G q v₂‖ := by
            gcongr; exact le_opNorm _ _
        _ ≤ (M₂ * (G₁ * ‖v₁‖)) * (G₁ * ‖v₂‖) := by
            gcongr
            · exact (le_opNorm _ v₁).trans (by gcongr)
            · exact (le_opNorm _ v₂).trans (by gcongr)
        _ = M₂ * G₁ ^ 2 * ‖v₁‖ * ‖v₂‖ := by ring
    have ht2 : ‖fderiv ℝ Ψ (G q) (fderiv ℝ (fderiv ℝ G) q v₁ v₂)‖ ≤
        M₁ * G₂ * ‖v₁‖ * ‖v₂‖ := by
      calc ‖fderiv ℝ Ψ (G q) (fderiv ℝ (fderiv ℝ G) q v₁ v₂)‖
          ≤ ‖fderiv ℝ Ψ (G q)‖ * ‖fderiv ℝ (fderiv ℝ G) q v₁ v₂‖ := le_opNorm _ _
        _ ≤ M₁ * (‖fderiv ℝ (fderiv ℝ G) q v₁‖ * ‖v₂‖) := by
            gcongr; exact hΨ1 _ hGq; exact le_opNorm _ _
        _ ≤ M₁ * ((‖fderiv ℝ (fderiv ℝ G) q‖ * ‖v₁‖) * ‖v₂‖) := by
            gcongr; exact le_opNorm _ _
        _ ≤ M₁ * ((G₂ * ‖v₁‖) * ‖v₂‖) := by gcongr
        _ = M₁ * G₂ * ‖v₁‖ * ‖v₂‖ := by ring
    calc ‖fderiv ℝ Ψ (G q) (fderiv ℝ (fderiv ℝ G) q v₁ v₂) +
            fderiv ℝ (fderiv ℝ Ψ) (G q) (fderiv ℝ G q v₁) (fderiv ℝ G q v₂)‖
        ≤ ‖fderiv ℝ Ψ (G q) (fderiv ℝ (fderiv ℝ G) q v₁ v₂)‖ +
            ‖fderiv ℝ (fderiv ℝ Ψ) (G q) (fderiv ℝ G q v₁) (fderiv ℝ G q v₂)‖ :=
          norm_add_le _ _
      _ ≤ M₁ * G₂ * ‖v₁‖ * ‖v₂‖ + M₂ * G₁ ^ 2 * ‖v₁‖ * ‖v₂‖ := add_le_add ht2 ht1
      _ = (M₂ * G₁ ^ 2 + M₁ * G₂) * ‖v₁‖ * ‖v₂‖ := by ring
  exact ⟨hpy, hpx, hΦ2⟩

end Helpers

/-- Main theorem for `XT3_GW_REG_FAMILY_RESIDUAL_DIFF_PTS` (`UniformMovingPoints`). -/
theorem proved : UniformMovingPoints := by
  intro I g w hg hw
  -- Extract global parameters and `g.D.k ≥ 6`, `g.D.Ω ∈ 𝓝 0`, `w.Embedded`.
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hΩ_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C_emb, r_emb, hC_emb, hr_emb, hemb⟩ := hw.2.2.2.2.1
  -- Pick a `p`-independent divisor chart for each marked point `i : Fin I.r`.
  let d : (i : Fin I.r) → DivisorChartData g i := fun i => (exists_divisor_chart hg hw i).some
  -- Per-index uniform constants (`p`-independent).
  let K : Fin I.r → ℝ := fun i => max 1 ‖((d i).A.symm : ℝ × ℝ →L[ℝ] PlaneCoord)‖
  let ρ : Fin I.r → ℝ := fun i => min (d i).ρ₀ (1 / (4 * K i * ((d i).M₂ + 1)))
  let R₀ : Fin I.r → ℝ := fun i =>
    min 1 (min r_emb (min ((d i).δ₀ / (2 * C_emb))
      (min (1 / (4 * K i * ((d i).M₂ + 1) * C_emb))
        (1 / (4 * K i * ((d i).M₁ + 1) * C_emb)))))
  let M₁_Φ : Fin I.r → ℝ := fun i => (d i).M₁ * C_emb
  let G₁ : ℝ := max 1 (2 * C_emb)
  let G₂ : ℝ := 3 * C_emb
  let M₂_Φ : Fin I.r → ℝ := fun i => (d i).M₂ * G₁ ^ 2 + (d i).M₁ * G₂
  let R_i : Fin I.r → ℝ := fun i => min (R₀ i / 2) (ρ i / (8 * K i * (M₁_Φ i + 1)))
  let C_i : Fin I.r → ℝ := fun i =>
    max (2 * K i * M₁_Φ i) ((4 * K i * M₁_Φ i + 2) * K i * M₂_Φ i * (1 + 2 * K i * M₁_Φ i))
  have hK_pos : ∀ i, 0 < K i := fun i => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hρ_pos : ∀ i, 0 < ρ i := fun i =>
    lt_min (d i).hρ₀ (div_pos zero_lt_one (by have := hK_pos i; have := (d i).hM₂; positivity))
  have hR₀_pos : ∀ i, 0 < R₀ i := fun i => by
    have hKi := hK_pos i; have hM₁i := (d i).hM₁; have hM₂i := (d i).hM₂; have hδi := (d i).hδ₀
    refine lt_min zero_lt_one (lt_min hr_emb (lt_min (by positivity)
      (lt_min (div_pos zero_lt_one (by positivity)) (div_pos zero_lt_one (by positivity)))))
  have hM₁Φ_nn : ∀ i, 0 ≤ M₁_Φ i := fun i => mul_nonneg (d i).hM₁ hC_emb.le
  have hM₂Φ_nn : ∀ i, 0 ≤ M₂_Φ i := fun i => by
    have := (d i).hM₁; have := (d i).hM₂; positivity
  have hRi_pos : ∀ i, 0 < R_i i := fun i =>
    lt_min (half_pos (hR₀_pos i))
      (div_pos (hρ_pos i) (by have := hK_pos i; have := hM₁Φ_nn i; positivity))
  have hCi_nn : ∀ i, 0 ≤ C_i i := fun i =>
    le_trans (by have := hK_pos i; have := hM₁Φ_nn i; positivity) (le_max_left _ _)
  -- Global `R > 0`, `C > 0`, and chart index assignment `idx`.
  let R : ℝ := Finset.univ.fold min (1 : ℝ) R_i
  let C : ℝ := 1 + ∑ i : Fin I.r, C_i i
  have hR_pos : 0 < R := pos_fold_min Finset.univ R_i fun i _ => hRi_pos i
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin I.r, C_i i := Finset.sum_nonneg fun i _ => hCi_nn i
    dsimp [C]; linarith
  refine ⟨R, C, fun i => (d i).idx, hR_pos, hC_pos, ?_⟩
  have hbranch_all : ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ i : Fin I.r, ∀ z ∈ ball (d i).z₀ (d i).ρ₀, (g.c.pos p (d i).idx z).val ∈ g.branch i :=
    Filter.eventually_all.mpr fun i => (d i).hbranch
  filter_upwards [hΩ_nhds, hemb, hw.2.2.2.2.2, hbranch_all] with p hpΩ hp_emb hp_good hp_branch
  have hp_sp : w.SpacesAt p := hp_good.1
  have hp_eq : w.EquationAt p := hp_good.2.1
  haveI : CompleteSpace (w.f p).X := hw.1 p
  -- Construct `ζ i` for each `i : Fin I.r` via `implicit_c2_uniform`.
  have hper : ∀ i : Fin I.r,
      ∃ ζ_i : (w.f p).X → PlaneCoord,
        ContDiffOn ℝ 2 ζ_i (ball 0 (2 * R)) ∧
        ∀ ξ ∈ ball (0 : (w.f p).X) (2 * R),
          ζ_i ξ ∈ disk 1 ∧
          w.pts p ξ i = g.c.pos p (d i).idx (ζ_i ξ) ∧
          ‖fderiv ℝ ζ_i ξ‖ ≤ C ∧
          ‖iteratedFDeriv ℝ 2 ζ_i ξ‖ ≤ C := by
    intro i
    let D := d i
    -- Linear evaluation map `L : (w.f p).X →ₗ[ℝ] (PlaneCoord → I.R)`
    let L : (w.f p).X →ₗ[ℝ] (PlaneCoord → I.R) :=
      { toFun := fun ξ => g.coreField p (w.fld p ξ) D.idx
        map_add' := fun ξ₁ ξ₂ => by
          funext z; simp [G.coreField]
        map_smul' := fun c ξ => by
          funext z; simp [G.coreField] }
    have hL_c3 : ∀ ξ : (w.f p).X, ContDiffOn ℝ 3 (L ξ) (disk 1) := by
      intro ξ
      obtain ⟨a, _, ha, _, _⟩ := (hp_sp.2.2.1 ξ).2
      exact compactSq_contDiffOn_three hk (ha D.idx)
    have hL_bd : ∀ ξ : (w.f p).X, ∀ z ∈ disk 1, ∀ l ≤ 3,
        ‖iteratedFDeriv ℝ l (L ξ) z‖ ≤ C_emb * ‖ξ‖ := by
      intro ξ z hz l hl
      exact (hp_emb ξ).2.2.1 D.idx z hz l (by omega)
    have hE_all := linear_core_eval_c2 L hC_emb.le hL_c3 hL_bd
    let E : (w.f p).X × PlaneCoord → I.R := fun q => L q.1 q.2
    let U : Set ((w.f p).X × PlaneCoord) := ball (0 : (w.f p).X) (R₀ i) ×ˢ ball D.z₀ (ρ i)
    let V : Set (PlaneCoord × I.R) := ball D.z₀ D.ρ₀ ×ˢ ball (0 : I.R) D.δ₀
    have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
    have hV_open : IsOpen V := isOpen_ball.prod isOpen_ball
    have hU_sub : U ⊆ univ ×ˢ disk 1 := by
      intro q hq
      exact ⟨trivial, D.hsub (ball_subset_ball (min_le_left _ _) hq.2)⟩
    have hE_c2 : ContDiffOn ℝ 2 E U := hE_all.1.mono hU_sub
    have hR₀_le1 : R₀ i ≤ 1 := min_le_left _ _
    have hR₀_le_r : R₀ i ≤ r_emb := (min_le_right _ _).trans (min_le_left _ _)
    have hR₀_le_δ : R₀ i ≤ D.δ₀ / (2 * C_emb) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hR₀_le_M₂ : R₀ i ≤ 1 / (4 * K i * (D.M₂ + 1) * C_emb) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    have hR₀_le_M₁ : R₀ i ≤ 1 / (4 * K i * (D.M₁ + 1) * C_emb) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have hmaps : ∀ q ∈ U, (q.2, E q) ∈ V := by
      intro q hq
      refine ⟨ball_subset_ball (min_le_left _ _) hq.2, ?_⟩
      rw [mem_ball_zero_iff]
      have hq1 : ‖q.1‖ < R₀ i := by simpa [mem_ball_zero_iff] using hq.1
      have hqz : q.2 ∈ disk 1 := D.hsub (ball_subset_ball (min_le_left _ _) hq.2)
      have hEq : ‖E q‖ ≤ C_emb * ‖q.1‖ := (hE_all.2 q.1 q.2 hqz).1
      have hC_R₀ : C_emb * R₀ i ≤ D.δ₀ / 2 := by
        calc C_emb * R₀ i ≤ C_emb * (D.δ₀ / (2 * C_emb)) := by gcongr
          _ = D.δ₀ / 2 := by field_simp; ring
      have hδ₀ : 0 < D.δ₀ := D.hδ₀
      calc ‖E q‖ ≤ C_emb * ‖q.1‖ := hEq
        _ ≤ C_emb * R₀ i := by gcongr
        _ ≤ D.δ₀ / 2 := hC_R₀
        _ < D.δ₀ := by linarith
    have hEx : ∀ q ∈ U, ‖partialX E q‖ ≤ C_emb := fun q hq =>
      (hE_all.2 q.1 q.2 (hU_sub hq).2).2.1
    have hEy : ∀ q ∈ U, ‖partialY E q‖ ≤ C_emb * R₀ i := fun q hq => by
      have hq1 : ‖q.1‖ ≤ R₀ i := (mem_ball_zero_iff.mp hq.1).le
      exact (hE_all.2 q.1 q.2 (hU_sub hq).2).2.2.1.trans (by gcongr)
    have hE1 : ∀ q ∈ U, ‖fderiv ℝ E q‖ ≤ G₁ := by
      intro q hq
      have hqz : q.2 ∈ disk 1 := (hU_sub hq).2
      have hq1 : ‖q.1‖ ≤ 1 := (mem_ball_zero_iff.mp hq.1).le.trans hR₀_le1
      have hE_diff : DifferentiableAt ℝ E q :=
        (hE_c2.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hq)
      refine opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _)) fun v => ?_
      have hv : v = (v.1, (0 : PlaneCoord)) + ((0 : (w.f p).X), v.2) := by ext <;> simp
      have h1 : fderiv ℝ E q v = partialX E q v.1 + partialY E q v.2 := by
        conv_lhs => rw [hv]
        rw [map_add]
        rfl
      rw [h1]
      calc ‖partialX E q v.1 + partialY E q v.2‖
          ≤ ‖partialX E q v.1‖ + ‖partialY E q v.2‖ := norm_add_le _ _
        _ ≤ ‖partialX E q‖ * ‖v.1‖ + ‖partialY E q‖ * ‖v.2‖ :=
            add_le_add (le_opNorm _ _) (le_opNorm _ _)
        _ ≤ C_emb * ‖v‖ + (C_emb * ‖q.1‖) * ‖v‖ := by
            gcongr
            · exact (hE_all.2 q.1 q.2 hqz).2.1
            · exact norm_fst_le v
            · exact (hE_all.2 q.1 q.2 hqz).2.2.1
            · exact norm_snd_le v
        _ ≤ C_emb * ‖v‖ + (C_emb * 1) * ‖v‖ := by gcongr
        _ = (2 * C_emb) * ‖v‖ := by ring
        _ ≤ G₁ * ‖v‖ := by gcongr; exact le_max_right _ _
    have hE2 : ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 E q‖ ≤ G₂ := by
      intro q hq
      have hq1 : ‖q.1‖ ≤ 1 := (mem_ball_zero_iff.mp hq.1).le.trans hR₀_le1
      have h2 := (hE_all.2 q.1 q.2 (hU_sub hq).2).2.2.2
      calc ‖iteratedFDeriv ℝ 2 E q‖ ≤ (2 + ‖q.1‖) * C_emb := h2
        _ ≤ (2 + 1) * C_emb := by gcongr
        _ = G₂ := by ring
    let Φ : (w.f p).X × PlaneCoord → ℝ × ℝ := fun q => D.Ψ (q.2, E q)
    have hΦ_all := comp_graph_c2_bounds hU_open hV_open D.hM₁ D.hM₂
      (le_trans zero_le_one (le_max_left _ _)) (by positivity) hC_emb.le
      (mul_nonneg hC_emb.le (hR₀_pos i).le)
      D.hΨ_c2 hE_c2 hmaps D.hΨ_d1 D.hΨ_d2 hEx hEy hE1 (le_max_left _ _) hE2
    -- Verify `implicit_c2_uniform` hypotheses for `Φ`
    have hΦ₀ : Φ (0, D.z₀) = 0 := by
      simp only [Φ, E, L, LinearMap.coe_mk, AddHom.coe_mk, map_zero, G.coreField]
      have hzero : (fun _ : PlaneCoord => (0 : I.R)) D.z₀ = 0 := rfl
      simpa using D.hΨ₀
    have hDy : ∀ q ∈ U, ‖partialY Φ q - D.A.toContinuousLinearMap‖ ≤ 1 / (2 * K i) := by
      intro q hq
      have hpy := (hΦ_all.2 q hq).1
      rw [hpy, ← D.hΨ_A, add_sub_right_comm]
      have hV_conv : Convex ℝ V := (convex_ball D.z₀ D.ρ₀).prod (convex_ball 0 D.δ₀)
      have hz0_V : (D.z₀, (0 : I.R)) ∈ V := ⟨mem_ball_self D.hρ₀, mem_ball_self D.hδ₀⟩
      have hGq_V : (q.2, E q) ∈ V := hmaps q hq
      have hlip : ‖fderiv ℝ D.Ψ (q.2, E q) - fderiv ℝ D.Ψ (D.z₀, 0)‖ ≤
          D.M₂ * ‖(q.2, E q) - (D.z₀, (0 : I.R))‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun t ht => ((D.hΨ_c2.fderiv_of_isOpen (m := 1) hV_open (by norm_num)).differentiableOn
            (by norm_num)).differentiableAt (hV_open.mem_nhds ht))
          (fun t ht => by rw [← norm_iteratedFDeriv_two_eq]; exact D.hΨ_d2 t ht)
          hV_conv hz0_V hGq_V
      have hdist : ‖(q.2, E q) - (D.z₀, (0 : I.R))‖ ≤ 1 / (4 * K i * (D.M₂ + 1)) := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have hqz : ‖q.2 - D.z₀‖ < ρ i := by simpa [dist_eq_norm] using hq.2
          exact hqz.le.trans (min_le_right _ _)
        · simp only [Prod.snd_sub, sub_zero]
          have hq1 : ‖q.1‖ ≤ R₀ i := (mem_ball_zero_iff.mp hq.1).le
          calc ‖E q‖ ≤ C_emb * ‖q.1‖ := (hE_all.2 q.1 q.2 (hU_sub hq).2).1
            _ ≤ C_emb * R₀ i := by gcongr
            _ ≤ C_emb * (1 / (4 * K i * (D.M₂ + 1) * C_emb)) := by gcongr
            _ = 1 / (4 * K i * (D.M₂ + 1)) := by
                have hKi := (hK_pos i).ne'
                have hM₂ := (by linarith [D.hM₂] : D.M₂ + 1 ≠ 0)
                have hCe := hC_emb.ne'
                field_simp; ring
      have hinl_le : ‖ContinuousLinearMap.inl ℝ PlaneCoord I.R‖ ≤ 1 :=
        opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
      have hinr_le : ‖ContinuousLinearMap.inr ℝ PlaneCoord I.R‖ ≤ 1 :=
        opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
      have ht1 : ‖partialX D.Ψ (q.2, E q) - partialX D.Ψ (D.z₀, 0)‖ ≤ 1 / (4 * K i) := by
        have hcomp : partialX D.Ψ (q.2, E q) - partialX D.Ψ (D.z₀, 0) =
            (fderiv ℝ D.Ψ (q.2, E q) - fderiv ℝ D.Ψ (D.z₀, 0)).comp
              (ContinuousLinearMap.inl ℝ PlaneCoord I.R) := by
          ext1 v; simp [partialX]
        rw [hcomp]
        calc ‖(fderiv ℝ D.Ψ (q.2, E q) - fderiv ℝ D.Ψ (D.z₀, 0)).comp
                (ContinuousLinearMap.inl ℝ PlaneCoord I.R)‖
            ≤ ‖fderiv ℝ D.Ψ (q.2, E q) - fderiv ℝ D.Ψ (D.z₀, 0)‖ *
                ‖ContinuousLinearMap.inl ℝ PlaneCoord I.R‖ := opNorm_comp_le _ _
          _ ≤ (D.M₂ * (1 / (4 * K i * (D.M₂ + 1)))) * 1 :=
              mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left hdist D.hM₂)) hinl_le
                (norm_nonneg _) (by have := hK_pos i; have := D.hM₂; positivity)
          _ = D.M₂ / (4 * K i * (D.M₂ + 1)) := by ring
          _ ≤ (D.M₂ + 1) / (4 * K i * (D.M₂ + 1)) := by
              gcongr
              · have := hK_pos i; have := D.hM₂; positivity
              · linarith
          _ = 1 / (4 * K i) := by
              have hKi := (hK_pos i).ne'
              have hM₂ := (by linarith [D.hM₂] : D.M₂ + 1 ≠ 0)
              field_simp; ring
      have ht2 : ‖(partialY D.Ψ (q.2, E q)).comp (partialY E q)‖ ≤ 1 / (4 * K i) := by
        have hpy_bd : ‖partialY D.Ψ (q.2, E q)‖ ≤ D.M₁ := by
          calc ‖partialY D.Ψ (q.2, E q)‖
              ≤ ‖fderiv ℝ D.Ψ (q.2, E q)‖ * ‖ContinuousLinearMap.inr ℝ PlaneCoord I.R‖ :=
                opNorm_comp_le _ _
            _ ≤ D.M₁ * 1 := mul_le_mul (D.hΨ_d1 _ hGq_V) hinr_le (norm_nonneg _) D.hM₁
            _ = D.M₁ := mul_one _
        calc ‖(partialY D.Ψ (q.2, E q)).comp (partialY E q)‖
            ≤ ‖partialY D.Ψ (q.2, E q)‖ * ‖partialY E q‖ := opNorm_comp_le _ _
          _ ≤ D.M₁ * (C_emb * R₀ i) :=
              mul_le_mul hpy_bd (hEy q hq) (norm_nonneg _) D.hM₁
          _ ≤ D.M₁ * (C_emb * (1 / (4 * K i * (D.M₁ + 1) * C_emb))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR₀_le_M₁ hC_emb.le) D.hM₁
          _ = D.M₁ / (4 * K i * (D.M₁ + 1)) := by
              have hKi := (hK_pos i).ne'
              have hM₁ := (by linarith [D.hM₁] : D.M₁ + 1 ≠ 0)
              have hCe := hC_emb.ne'
              field_simp; ring
          _ ≤ (D.M₁ + 1) / (4 * K i * (D.M₁ + 1)) := by
              gcongr
              · have := hK_pos i; have := D.hM₁; positivity
              · linarith
          _ = 1 / (4 * K i) := by
              have hKi := (hK_pos i).ne'
              have hM₁ := (by linarith [D.hM₁] : D.M₁ + 1 ≠ 0)
              field_simp; ring
      calc ‖partialX D.Ψ (q.2, E q) - partialX D.Ψ (D.z₀, 0) +
              (partialY D.Ψ (q.2, E q)).comp (partialY E q)‖
          ≤ ‖partialX D.Ψ (q.2, E q) - partialX D.Ψ (D.z₀, 0)‖ +
              ‖(partialY D.Ψ (q.2, E q)).comp (partialY E q)‖ := norm_add_le _ _
        _ ≤ 1 / (4 * K i) + 1 / (4 * K i) := add_le_add ht1 ht2
        _ = 1 / (2 * K i) := by ring
    have hRi_le : 2 * R_i i ≤ R₀ i := by
      have := min_le_left (R₀ i / 2) (ρ i / (8 * K i * (M₁_Φ i + 1)))
      linarith
    have hR_small : 8 * K i * M₁_Φ i * R_i i ≤ ρ i := by
      have hle : R_i i ≤ ρ i / (8 * K i * (M₁_Φ i + 1)) := min_le_right _ _
      have hKi := hK_pos i
      have hM₁ := hM₁Φ_nn i
      have hRi := (hRi_pos i).le
      calc 8 * K i * M₁_Φ i * R_i i
          ≤ 8 * K i * (M₁_Φ i + 1) * (ρ i / (8 * K i * (M₁_Φ i + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hle hRi
              (by positivity)
        _ = ρ i := by
            have hne : 8 * K i * (M₁_Φ i + 1) ≠ 0 := by positivity
            field_simp
    obtain ⟨ζ_i, hζ_c2, hζ_prop⟩ := implicit_c2_uniform
      (hRi_pos i) hRi_le (hρ_pos i) (hK_pos i) (hM₁Φ_nn i) (hM₂Φ_nn i)
      (le_max_right _ _) hR_small hΦ₀ hΦ_all.1 hDy
      (fun q hq => (hΦ_all.2 q hq).2.1) (fun q hq => (hΦ_all.2 q hq).2.2)
    have hR_le_Ri : R ≤ R_i i := fold_min_le_of_mem Finset.univ R_i (Finset.mem_univ i)
    have hball_sub : ball (0 : (w.f p).X) (2 * R) ⊆ ball 0 (2 * R_i i) :=
      ball_subset_ball (by linarith)
    refine ⟨ζ_i, hζ_c2.mono hball_sub, fun ξ hξ => ?_⟩
    obtain ⟨hζ_ball, hζ_zero, _, hζ_d1, hζ_d2⟩ := hζ_prop ξ (hball_sub hξ)
    have hζ_ρ₀ : ζ_i ξ ∈ ball D.z₀ D.ρ₀ := ball_subset_ball (min_le_left _ _) hζ_ball
    have hζ_disk : ζ_i ξ ∈ disk 1 := D.hsub hζ_ρ₀
    have hξ_R₀ : ‖ξ‖ < R₀ i :=
      lt_of_lt_of_le (mem_ball_zero_iff.mp (hball_sub hξ)) hRi_le
    have hξ_dom : ξ ∈ w.dom p := (hp_emb ξ).1 (hξ_R₀.le.trans hR₀_le_r)
    -- Prove `w.pts p ξ i = g.c.pos p D.idx (ζ_i ξ)` via `w.dom p` uniqueness and `w.ResidueAt`
    have hpts_eq : w.pts p ξ i = g.c.pos p D.idx (ζ_i ξ) := by
      have hq_V : (ζ_i ξ, E (ξ, ζ_i ξ)) ∈ V :=
        hmaps (ξ, ζ_i ξ) ⟨mem_ball_zero_iff.mpr hξ_R₀, hζ_ball⟩
      have hmap_in : (w.tuple p ξ).map (g.c.pos p D.idx (ζ_i ξ)) ∈
          (g.D.S.input.Dpt i).interior := by
        have hu_eq : g.u p (g.c.pos p D.idx (ζ_i ξ)) = g.u 0 (g.c.pos 0 D.idx (ζ_i ξ)) :=
          (hg.2.2.2.2.1.2.2 p hpΩ).2.1 D.idx (ζ_i ξ) (ball_subset_ball (by norm_num) hζ_disk)
        have hfld_eq : (g.frame D.idx (ζ_i ξ)).symm (E (ξ, ζ_i ξ)) =
            w.fld p ξ (g.c.pos p D.idx (ζ_i ξ)) := by
          simp [E, L, G.coreField]
        have hiff := (D.hΨ_iff (ζ_i ξ, E (ξ, ζ_i ξ)) hq_V).mpr hζ_zero
        simpa [W.tuple, hu_eq, hfld_eq] using hiff
      have hq_br : (g.c.pos p D.idx (ζ_i ξ)).val ∈ g.branch i :=
        hp_branch i (ζ_i ξ) hζ_ρ₀
      obtain ⟨_, hres_pts, _⟩ := hp_eq.1 ξ hξ_dom
      obtain ⟨q_uniq, _, huniq⟩ := hξ_dom.2.2.2 i
      have h1 := huniq (w.pts p ξ i) ⟨(hres_pts i).1, (hres_pts i).2.1⟩
      have h2 := huniq (g.c.pos p D.idx (ζ_i ξ)) ⟨hq_br, hmap_in⟩
      exact h1.trans h2.symm
    have hCi_le_C : C_i i ≤ C := by
      have hle := Finset.single_le_sum (fun j _ => hCi_nn j) (Finset.mem_univ i)
      dsimp [C]; linarith
    exact ⟨hζ_disk, hpts_eq,
      hζ_d1.trans ((le_max_left _ _).trans hCi_le_C),
      hζ_d2.trans ((le_max_right _ _).trans hCi_le_C)⟩
  choose ζ hζ using hper
  exact ⟨ζ, hζ⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic
