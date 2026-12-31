import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.TargetApprox

/-! Part 2 of `InclusionAndDensity`: density of `W^{k₀-1, 2}` target forms in `W^{k-1, p}`. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
set_option maxHeartbeats 1600000

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private theorem chartSobolevNorm_zero {U : Set PlaneCoord} {m : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) : chartSobolevNorm U m p (fun _ => (0 : ℝ)) = 0 := by
  have hppos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le one_pos hp.1.le).ne' hp.2.ne
  have h0jet : HasChartWeakJet U m p (fun _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := fun ab _ => by
    refine ⟨?_, Memℒp.zero⟩
    unfold chartWeakDerivMulti
    induction (chartDirectionWord ab) with
    | nil => exact EventuallyEq.rfl
    | cons v w ih =>
      exact ⟨fun _ => 0, ih, (locallyIntegrable_const 0).locallyIntegrableOn _,
        (locallyIntegrable_const 0).locallyIntegrableOn _, fun _ _ => by simp⟩
  have hpow : chartSobolevNormPow U m p (fun _ => 0) = 0 :=
    le_antisymm ((iInf₂_le (fun _ _ => (0 : ℝ)) h0jet).trans (by
      simp [chartJetNormPow, ENNReal.zero_rpow_of_pos hppos])) (zero_le _)
  simp [chartSobolevNorm, chartSobolevENorm, hpow, ENNReal.zero_rpow_of_pos (inv_pos.2 hppos)]

private theorem model_eta_injective {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    (M : Model a k p) : Function.Injective M.η := by
  have hp : IsSobolevExponent (ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one M.order.1)).mpr M.order.1,
     ENNReal.ofReal_lt_top⟩
  intro y₁ y₂ heq
  have hsub : M.η (y₁ - y₂) = 0 := by rw [map_sub, heq, sub_self]
  have hnorm : ‖y₁ - y₂‖ = 0 := by
    rw [M.tnorm, hsub]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h0 : M.H.target (0 : NormalizedSections J a.domain a.u) l i j = fun _ => 0 := by
      funext y; simp [Cover.target, Cover.components]
    rw [h0]; exact chartSobolevNorm_zero hp
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private theorem approx_piece {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {k₀ : ℕ}
    (M : Model a k p) (M₀ : Model a k₀ 2)
    (χ : a.domain.curve.N → ℝ) (K : Set PlaneCoord) (i : Fin M.H.count)
    (hχ_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hK_comp : IsCompact K) (hK_core : K ⊆ M.H.core i)
    (hχ_supp : ∀ z, χ z ≠ 0 → z ∈ (M.H.coord i).source ∧ M.H.coord i z ∈ K)
    {s : NormalizedSections J a.domain a.u}
    (hs_form : Form a s) (hs_sob : ∀ l, M.H.sobolev (k - 1) p (M.H.target s l))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (y_i w_i : M.Y), M.η y_i = (fun z v => χ z • s z v) ∧
      M.η w_i ∈ Set.range M₀.η ∧ ‖w_i - y_i‖ < ε := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  let p_enn : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p_enn := by
    refine ⟨?_, ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one M.order.1)).mpr M.order.1
  let sᵢ : NormalizedSections J a.domain a.u := fun z v => χ z • s z v
  have hsᵢ_form : Form a sᵢ := fun z => by
    obtain ⟨⟨L, hL⟩, hanti⟩ := hs_form z
    refine ⟨⟨χ z • L, funext fun v => by simp [sᵢ, hL]⟩, fun v => ?_⟩
    simp only [sᵢ, hanti v, _root_.map_smul, smul_neg]
  have hsᵢ_supp : ∀ z, z ∉ (M.H.coord i).symm '' K → ∀ v, sᵢ z v = 0 := by
    intro z hz v
    by_cases hχ0 : χ z = 0
    · simp [sᵢ, hχ0]
    · obtain ⟨hz_src, hyK⟩ := hχ_supp z hχ0
      exact absurd ⟨M.H.coord i z, hyK, (M.H.coord i).left_inv hz_src⟩ hz
  have hsᵢ_target_eq : ∀ l i' j' y', M.H.target sᵢ l i' j' y' =
      χ ((M.H.coord i').symm y') * M.H.target s l i' j' y' := by
    intro l i' j' y'
    simp only [Cover.target, Cover.components, sᵢ, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
  have hsᵢ_sob_i : ∀ l j, IsChartSobolev (M.H.core i) (k - 1) p_enn (M.H.target sᵢ l i j) := by
    have hM_cd : ∀ r : ℕ, ContDiffOn ℝ r
        (fun y (_ _ : Unit) => χ ((M.H.coord i).symm y)) (M.H.coord i).target := fun r =>
      contDiffOn_pi.mpr fun _ => contDiffOn_pi.mpr fun _ => fun y hy => by
        have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (M.H.coord i).symm y :=
          (M.H.inv i).contMDiffAt ((M.H.coord i).open_target.mem_nhds hy)
        exact ((contMDiffAt_iff_contDiffAt.mp ((hχ_cd _).comp y h1)).of_le
          (by exact_mod_cast le_top)).contDiffWithinAt
    obtain ⟨_, _, hmul⟩ := chartCalculus.2.2.1 Unit (M.H.coord i).target (M.H.coord i).open_target
      (fun y _ _ => χ ((M.H.coord i).symm y)) hM_cd (k - 1) p_enn hp
      (M.H.core i) (M.H.isOpen i) (M.H.compact i)
    intro l j
    have hf : IsChartSobolevVec (M.H.core i) (k - 1) p_enn (fun y (_ : Unit) => M.H.target s l i j y) :=
      fun _ => (hs_sob l i j).1
    have hres := (hmul _ hf).1 ()
    have heq : (fun y => Matrix.mulVec (fun (_ _ : Unit) => χ ((M.H.coord i).symm y))
        (fun _ => M.H.target s l i j y) ()) = M.H.target sᵢ l i j := by
      funext y; simp [Matrix.mulVec, dotProduct, hsᵢ_target_eq]
    rwa [heq] at hres
  have hsᵢ_range : sᵢ ∈ Set.range M.η := by
    rw [M.target]
    refine ⟨hsᵢ_form, fun l i' j' => ⟨?_, ?_⟩⟩
    · obtain ⟨_, _, hbd⟩ := supported_target_norm_le M.H i i' hK_comp hK_core (k - 1) hp
      exact (hbd sᵢ (fun z => (hsᵢ_form z).1) hsᵢ_supp hsᵢ_sob_i l j').1
    · have hc1 : ContinuousOn (fun y' => χ ((M.H.coord i').symm y')) (M.H.core i') :=
        hχ_cd.continuous.comp_continuousOn
          ((M.H.coord i').continuousOn_symm.mono (subset_closure.trans (M.H.compact i').2))
      have heq : M.H.target sᵢ l i' j' =
          fun y' => χ ((M.H.coord i').symm y') * M.H.target s l i' j' y' :=
        funext (hsᵢ_target_eq l i' j')
      rw [heq]; exact hc1.mul (hs_sob l i' j').2
  obtain ⟨yᵢ, hyᵢ⟩ := hsᵢ_range
  have hmoll_all : ∀ q : Fin 2 × Fin M.H.dim,
      ∃ (K' : Set PlaneCoord) (ε₀ : ℝ), IsCompact K' ∧ K' ⊆ M.H.core i ∧ 0 < ε₀ ∧
        (∀ δ ∈ Set.Ioo 0 ε₀, ∀ y ∉ K', mollify (M.H.core i) δ (M.H.target sᵢ q.1 i q.2) y = 0) ∧
        Tendsto (fun δ => chartSobolevNorm (M.H.core i) (k - 1) p_enn
            (fun y => mollify (M.H.core i) δ (M.H.target sᵢ q.1 i q.2) y - M.H.target sᵢ q.1 i q.2 y))
          (𝓝[>] 0) (𝓝 0) := by
    intro q
    refine mollify_tendsto_sobolevNorm (M.H.isOpen i) hK_comp hK_core hp (hsᵢ_sob_i q.1 q.2) ?_
    intro y hy hyK
    have hz : (M.H.coord i).symm y ∉ (M.H.coord i).symm '' K := by
      rintro ⟨y₀, hy₀K, heq⟩
      have h1 : y₀ = y := by
        have := congrArg (M.H.coord i) heq
        rwa [(M.H.coord i).right_inv ((M.H.compact i).2 (subset_closure (hK_core hy₀K))),
          (M.H.coord i).right_inv ((M.H.compact i).2 (subset_closure hy))] at this
      exact hyK (h1 ▸ hy₀K)
    simp only [Cover.target, Cover.components, hsᵢ_supp _ hz, map_zero, Pi.zero_apply]
  choose K' ε₀ hK'_comp hK'_core hε₀ hK'_zero htend using hmoll_all
  let K_big : Set PlaneCoord := K ∪ ⋃ q : Fin 2 × Fin M.H.dim, K' q
  have hK_big_comp : IsCompact K_big := hK_comp.union (isCompact_iUnion hK'_comp)
  have hK_big_core : K_big ⊆ M.H.core i :=
    Set.union_subset hK_core (Set.iUnion_subset hK'_core)
  choose C_tr hC_tr_pos hC_tr using fun i' : Fin M.H.count =>
    supported_target_norm_le M.H i i' hK_big_comp hK_big_core (k - 1) hp
  let Uᵢ : Set PlaneCoord :=
    (M.H.coord i).target ∩
      (fun y => a.u (a.domain.curve.ν ((M.H.coord i).symm y))) ⁻¹'
        (chartAt V (M.H.center i)).source
  have hUᵢ : IsOpen Uᵢ :=
    (a.smooth.continuous.comp_continuousOn (M.H.coord i).continuousOn_symm).isOpen_inter_preimage
      (M.H.coord i).open_target (chartAt V (M.H.center i)).open_source
  have hrelᵢ : IsChartRelCompact (M.H.core i) Uᵢ :=
    ⟨(M.H.compact i).1, fun y hy => ⟨(M.H.compact i).2 hy, M.H.fits i y hy⟩⟩
  have hAP_cd : ∀ r : ℕ, ContDiffOn ℝ r (fun y p q => antiProjMatrix M.H i y p q) Uᵢ :=
    fun r => contDiffOn_pi.mpr fun p => contDiffOn_pi.mpr fun q =>
      (antiProjMatrix_contDiffOn M.H i p q).of_le (by exact_mod_cast le_top)
  obtain ⟨C_ap, hC_ap_pos, hAP_mul⟩ := chartCalculus.2.2.1 (Fin 2 × Fin M.H.dim) Uᵢ hUᵢ
    (antiProjMatrix M.H i) hAP_cd (k - 1) p_enn hp (M.H.core i) (M.H.isOpen i) hrelᵢ
  let B : ℝ := 2 * (M.H.dim : ℝ) * (∑ i' : Fin M.H.count, C_tr i') * C_ap + 1
  have hB_pos : 0 < B := by
    have hsum : 0 ≤ ∑ i' : Fin M.H.count, C_tr i' :=
      Finset.sum_nonneg fun i' _ => (hC_tr_pos i').le
    positivity
  have htend_sum : Tendsto (fun δ => ∑ q : Fin 2 × Fin M.H.dim,
      chartSobolevNorm (M.H.core i) (k - 1) p_enn
        (fun y => mollify (M.H.core i) δ (M.H.target sᵢ q.1 i q.2) y - M.H.target sᵢ q.1 i q.2 y))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun q _ => htend q)
  have hε_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ q, δ ∈ Set.Ioo 0 (ε₀ q)) ∧
      (∑ q : Fin 2 × Fin M.H.dim, chartSobolevNorm (M.H.core i) (k - 1) p_enn
        (fun y => mollify (M.H.core i) δ (M.H.target sᵢ q.1 i q.2) y - M.H.target sᵢ q.1 i q.2 y)) <
        ε / B := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q, δ ∈ Set.Ioo 0 (ε₀ q) :=
      eventually_all.mpr fun q => by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hε₀ q))]
          with δ hpos hlt using ⟨hpos, hlt⟩
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), _ < ε / B :=
      htend_sum.eventually (Iio_mem_nhds (div_pos hε hB_pos))
    exact h1.and h2
  obtain ⟨δ, hδ_ioo, hδ_small⟩ := hε_ev.exists
  let g : Fin 2 → Fin M.H.dim → PlaneCoord → ℝ :=
    fun l j => mollify (M.H.core i) δ (M.H.target sᵢ l i j)
  have hg_cd : ∀ l j, ContDiff ℝ ∞ (g l j) := fun l j => by
    have hli : LocallyIntegrableOn (M.H.target sᵢ l i j) (M.H.core i) volume := by
      obtain ⟨G, hG⟩ := hsᵢ_sob_i l j
      have h00 : (0, 0) ∈ chartMultiIndices (k - 1) := by simp [chartMultiIndices]
      exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (((hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm).locallyIntegrable hp.1.le)
    have hpos : 0 < δ := (hδ_ioo (l, j)).1
    exact contDiff_infty.mpr fun m => mollify_contDiff (M.H.core i) (M.H.isOpen i) δ hpos _ hli m
  have hg_supp : ∀ l j, ∀ y ∉ K_big, g l j y = 0 := fun l j y hy =>
    hK'_zero (l, j) δ (hδ_ioo (l, j)) y (fun h => hy (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨(l, j), h⟩)))
  let Lᵢ : NormalizedSections J a.domain a.u := reconstructSection M.H i g
  let tᵢ : NormalizedSections J a.domain a.u := antiProj Lᵢ
  have htᵢ_form : Form a tᵢ := antiProj_form (reconstructSection_linear M.H i g)
  have htᵢ_supp : ∀ z, z ∉ (M.H.coord i).symm '' K_big → ∀ v, tᵢ z v = 0 := fun z hz =>
    antiProj_supp (reconstructSection_supp M.H i hK_big_core hg_supp hz)
  have htᵢ_cd : ∀ l j, ContDiffOn ℝ ∞ (M.H.target tᵢ l i j) (M.H.core i) := fun l j y hy => by
    have hsum : ContDiffAt ℝ ∞ (fun u => ∑ q : Fin 2 × Fin M.H.dim,
        antiProjMatrix M.H i u (l, j) q * g q.1 q.2 u) y :=
      ContDiffAt.sum fun q _ =>
        ((antiProjMatrix_contDiffOn M.H i (l, j) q).contDiffAt
          (hUᵢ.mem_nhds (hrelᵢ.2 (subset_closure hy)))).mul (hg_cd q.1 q.2).contDiffAt
    refine (hsum.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(M.H.isOpen i).mem_nhds hy] with u hu
    rw [target_antiProj_eq_mulVec M.H i (reconstructSection_linear M.H i g) hu l j]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => by rw [target_reconstructSection M.H i g hu q.1 q.2]
  have htᵢ_M₀ : tᵢ ∈ Set.range M₀.η := by
    rw [M₀.target]
    exact ⟨htᵢ_form, fun l' => smooth_supported_mem_target M.H M₀.H i hK_big_comp hK_big_core
      (fun z => (htᵢ_form z).1) htᵢ_supp htᵢ_cd (k₀ - 1) (by norm_num) l'⟩
  have htᵢ_M : tᵢ ∈ Set.range M.η := by
    rw [M.target]
    exact ⟨htᵢ_form, fun l' => smooth_supported_mem_target M.H M.H i hK_big_comp hK_big_core
      (fun z => (htᵢ_form z).1) htᵢ_supp htᵢ_cd (k - 1) M.order.1 l'⟩
  obtain ⟨wᵢ, hwᵢ⟩ := htᵢ_M
  refine ⟨yᵢ, wᵢ, hyᵢ, hwᵢ.symm ▸ htᵢ_M₀, ?_⟩
  let dᵢ : NormalizedSections J a.domain a.u := fun z v => Lᵢ z v - sᵢ z v
  have hdᵢ_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      dᵢ z = ⇑L := fun z => by
    obtain ⟨L₁, hL₁⟩ := reconstructSection_linear M.H i g z
    obtain ⟨L₂, hL₂⟩ := (hsᵢ_form z).1
    exact ⟨L₁ - L₂, funext fun v => by simp [dᵢ, Lᵢ, hL₁, hL₂]⟩
  have hdiff_eq : M.η (wᵢ - yᵢ) = antiProj dᵢ := by
    funext z v
    have h1 : M.η (wᵢ - yᵢ) z v = tᵢ z v - sᵢ z v := by
      rw [map_sub, hwᵢ, hyᵢ]; rfl
    rw [h1]
    have h2 : sᵢ z v = antiProj sᵢ z v := congrFun (congrFun (antiProj_eq_self hsᵢ_form).symm z) v
    rw [h2]
    simp only [tᵢ, antiProj, dᵢ, map_sub]
    module
  have hdiff_supp : ∀ z, z ∉ (M.H.coord i).symm '' K_big → ∀ v, antiProj dᵢ z v = 0 := fun z hz =>
    antiProj_supp fun v => by
      have h1 := reconstructSection_supp M.H i hK_big_core hg_supp hz v
      have h2 := hsᵢ_supp z (fun h => hz (Set.image_mono Set.subset_union_left h)) v
      simp [dᵢ, Lᵢ, h1, h2]
  have hdᵢ_sob : IsChartSobolevVec (M.H.core i) (k - 1) p_enn
      (fun y (q : Fin 2 × Fin M.H.dim) => M.H.target dᵢ q.1 i q.2 y) := fun q => by
    have heq : (fun y => M.H.target dᵢ q.1 i q.2 y) =ᵐ[volume.restrict (M.H.core i)]
        fun y => g q.1 q.2 y - M.H.target sᵢ q.1 i q.2 y :=
      (ae_restrict_iff' (M.H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
        simp only [Cover.target, Cover.components, dᵢ, Lᵢ, map_sub, Pi.sub_apply]
        rw [← target_reconstructSection M.H i g hy q.1 q.2]; rfl)
    have hg_sob : IsChartSobolev (M.H.core i) (k - 1) p_enn (g q.1 q.2) :=
      (isChartSobolev_of_contDiffOn isOpen_univ (M.H.isOpen i)
        ⟨(M.H.compact i).1, Set.subset_univ _⟩ hp (contDiff_infty.mp (hg_cd q.1 q.2) (k - 1)).contDiffOn).1
    obtain ⟨G₁, hG₁⟩ := hg_sob
    obtain ⟨G₂, hG₂⟩ := hsᵢ_sob_i q.1 q.2
    have hsub_sob : IsChartSobolev (M.H.core i) (k - 1) p_enn (fun y => g q.1 q.2 y - M.H.target sᵢ q.1 i q.2 y) := by
      have h := ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.addJet (M.H.core i) (M.H.isOpen i)
        (k - 1) p_enn hp (g q.1 q.2) (fun y => (-1) * M.H.target sᵢ q.1 i q.2 y) _ _ hG₁
        (ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.smulJet (M.H.core i) (k - 1) p_enn (-1) _ _ hG₂)
      refine ⟨fun ab x => G₁ ab x + -1 * G₂ ab x, by
        rwa [show (fun x => g q.1 q.2 x + (fun y => (-1) * M.H.target sᵢ q.1 i q.2 y) x) = (fun y => g q.1 q.2 y - M.H.target sᵢ q.1 i q.2 y) by ext y; ring] at h⟩
    exact (chartCalculus.1 (M.H.core i) (M.H.isOpen i) (k - 1) p_enn hp _ _ heq.symm hsub_sob).1
  obtain ⟨hap_sob, hap_le⟩ := hAP_mul (fun y q => M.H.target dᵢ q.1 i q.2 y) hdᵢ_sob
  have hap_eq : ∀ q : Fin 2 × Fin M.H.dim,
      (fun y => (antiProjMatrix M.H i y).mulVec (fun r => M.H.target dᵢ r.1 i r.2 y) q) =ᵐ[volume.restrict (M.H.core i)]
        M.H.target (antiProj dᵢ) q.1 i q.2 := fun q =>
    (ae_restrict_iff' (M.H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy =>
      (target_antiProj_eq_mulVec M.H i hdᵢ_lin hy q.1 q.2).symm)
  have hap_sob_i : ∀ l j, IsChartSobolev (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) l i j) :=
    fun l j => (chartCalculus.1 (M.H.core i) (M.H.isOpen i) (k - 1) p_enn hp _ _ (hap_eq (l, j)) (hap_sob (l, j))).1
  have hap_sum_le : ∑ l : Fin 2, ∑ j : Fin M.H.dim,
      chartSobolevNorm (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) l i j) ≤
      C_ap * ∑ q : Fin 2 × Fin M.H.dim,
        chartSobolevNorm (M.H.core i) (k - 1) p_enn (fun y => g q.1 q.2 y - M.H.target sᵢ q.1 i q.2 y) := by
    rw [show (∑ l : Fin 2, ∑ j : Fin M.H.dim,
        chartSobolevNorm (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) l i j)) =
        ∑ q : Fin 2 × Fin M.H.dim,
          chartSobolevNorm (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) q.1 i q.2) from
      (Fintype.sum_prod_type (fun q : Fin 2 × Fin M.H.dim =>
        chartSobolevNorm (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) q.1 i q.2))).symm]
    have h1 : ∑ q : Fin 2 × Fin M.H.dim,
        chartSobolevNorm (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) q.1 i q.2) =
        chartSobolevNormVec (M.H.core i) (k - 1) p_enn
          (fun y => (antiProjMatrix M.H i y).mulVec (fun r => M.H.target dᵢ r.1 i r.2 y)) :=
      Finset.sum_congr rfl fun q _ =>
        (chartCalculus.1 (M.H.core i) (M.H.isOpen i) (k - 1) p_enn hp _ _ (hap_eq q) (hap_sob q)).2.2.symm
    have h2 : chartSobolevNormVec (M.H.core i) (k - 1) p_enn
        (fun y (q : Fin 2 × Fin M.H.dim) => M.H.target dᵢ q.1 i q.2 y) =
        ∑ q : Fin 2 × Fin M.H.dim,
          chartSobolevNorm (M.H.core i) (k - 1) p_enn (fun y => g q.1 q.2 y - M.H.target sᵢ q.1 i q.2 y) :=
      Finset.sum_congr rfl fun q _ => by
        have heq : (fun y => M.H.target dᵢ q.1 i q.2 y) =ᵐ[volume.restrict (M.H.core i)]
            fun y => g q.1 q.2 y - M.H.target sᵢ q.1 i q.2 y :=
          (ae_restrict_iff' (M.H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
            simp only [Cover.target, Cover.components, dᵢ, Lᵢ, map_sub, Pi.sub_apply]
            rw [← target_reconstructSection M.H i g hy q.1 q.2]; rfl)
        exact (chartCalculus.1 (M.H.core i) (M.H.isOpen i) (k - 1) p_enn hp _ _ heq (hdᵢ_sob q)).2.2
    rw [h1, ← h2]
    exact hap_le
  rw [M.tnorm, hdiff_eq]
  set S_moll : ℝ := ∑ q : Fin 2 × Fin M.H.dim,
    chartSobolevNorm (M.H.core i) (k - 1) p_enn (fun y => g q.1 q.2 y - M.H.target sᵢ q.1 i q.2 y)
  have hS_nn : 0 ≤ S_moll := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have htot : ∑ l' : Fin 2, M.H.norm (k - 1) p (M.H.target (antiProj dᵢ) l') ≤
      (2 * (M.H.dim : ℝ) * (∑ i' : Fin M.H.count, C_tr i') * C_ap) * S_moll := by
    calc ∑ l' : Fin 2, ∑ i' : Fin M.H.count, ∑ j' : Fin M.H.dim,
            chartSobolevNorm (M.H.core i') (k - 1) p_enn (M.H.target (antiProj dᵢ) l' i' j')
        ≤ ∑ _l' : Fin 2, ∑ i' : Fin M.H.count, ∑ _j' : Fin M.H.dim,
            C_tr i' * (∑ l : Fin 2, ∑ j : Fin M.H.dim,
              chartSobolevNorm (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) l i j)) :=
          Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ =>
            (hC_tr i' (antiProj dᵢ) (fun z => (antiProj_form hdᵢ_lin z).1) hdiff_supp hap_sob_i l' j').2
      _ = 2 * (M.H.dim : ℝ) * (∑ i' : Fin M.H.count, C_tr i') *
            (∑ l : Fin 2, ∑ j : Fin M.H.dim,
              chartSobolevNorm (M.H.core i) (k - 1) p_enn (M.H.target (antiProj dᵢ) l i j)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, ← Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      _ ≤ 2 * (M.H.dim : ℝ) * (∑ i' : Fin M.H.count, C_tr i') * (C_ap * S_moll) :=
          mul_le_mul_of_nonneg_left hap_sum_le
            (by have := Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) => (hC_tr_pos i').le; positivity)
      _ = (2 * (M.H.dim : ℝ) * (∑ i' : Fin M.H.count, C_tr i') * C_ap) * S_moll := by ring
  calc ∑ l' : Fin 2, M.H.norm (k - 1) p (M.H.target (antiProj dᵢ) l')
      ≤ (2 * (M.H.dim : ℝ) * (∑ i' : Fin M.H.count, C_tr i') * C_ap) * S_moll := htot
    _ ≤ B * S_moll := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hS_nn
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hδ_small hB_pos
    _ = ε := mul_div_cancel₀ ε hB_pos.ne'

/-- Density of `W^{k₀-1, 2}` target forms in the `W^{k-1, p}` target model. -/
theorem target_density {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {k₀ : ℕ}
    (M : Model a k p) (M₀ : Model a k₀ 2) : Dense {y : M.Y | M.η y ∈ Set.range M₀.η} := by
  rw [Metric.dense_iff]; intro y ε hε
  have hs := (M.target (M.η y)).1 ⟨y, rfl⟩
  obtain ⟨χ, K, hχ_cd, hK_comp, hK_core, hχ_supp, hχ_sum⟩ := exists_smooth_partition_of_unity M.H
  have hN_pos : (0 : ℝ) < (M.H.count : ℝ) + 1 := by positivity
  choose yᵢ wᵢ hyᵢ hwᵢ hdist using fun i : Fin M.H.count =>
    approx_piece M M₀ (χ i) (K i) i (hχ_cd i) (hK_comp i) (hK_core i) (hχ_supp i)
      hs.1 hs.2 (div_pos hε hN_pos)
  have hsum_y : ∑ i : Fin M.H.count, yᵢ i = y := by
    apply model_eta_injective M; rw [map_sum]; funext z v
    have heval : (∑ i : Fin M.H.count, M.η (yᵢ i)) z v = ∑ i : Fin M.H.count, M.η (yᵢ i) z v := by
      induction (Finset.univ : Finset (Fin M.H.count)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [heval]; simp_rw [hyᵢ]; rw [← Finset.sum_smul, hχ_sum z, one_smul]
  refine ⟨∑ i : Fin M.H.count, wᵢ i, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← hsum_y, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin M.H.count, (wᵢ i - yᵢ i)‖
        ≤ ∑ i : Fin M.H.count, ‖wᵢ i - yᵢ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin M.H.count, (ε / ((M.H.count : ℝ) + 1)) := Finset.sum_le_sum fun i _ => (hdist i).le
      _ = (M.H.count : ℝ) * (ε / ((M.H.count : ℝ) + 1)) := by simp
      _ < ((M.H.count : ℝ) + 1) * (ε / ((M.H.count : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hN_pos)
      _ = ε := mul_div_cancel₀ ε hN_pos.ne'
  · choose vᵢ hvᵢ using hwᵢ; exact ⟨∑ i : Fin M.H.count, vᵢ i, by simp [map_sum, hvᵢ]⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
