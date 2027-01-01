import ImplicitAtlas.Impl.Full.GW.CokernelComparison.TargetSpace
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneMollify

/-!
# Density of smooth `(0,1)`-forms in `SobolevForm H k p`

Proves that for every cover `H`, `k : ℕ`, `1 < p`, and `ζ` with `SobolevForm H k p ζ`, there exist
smooth forms `η` arbitrarily close to `ζ` in `formNorm H k p` (valid for all `k ≥ 1`, including
`k = 1` where `ζ` need not be continuous).
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- A compactly supported smooth `(0,1)`-form in one chart `i` is a `SmoothForm a`. -/
theorem smoothForm_of_chart_supported (H : Cover a) (i : Fin H.count)
    {K' : Set PlaneCoord} (hK' : IsCompact K') (hK'c : K' ⊆ H.core i)
    {s : NormalizedSections J a.domain a.u} (hs_form : Vertical.Form a s)
    (hs_supp : ∀ z, z ∉ (H.coord i).symm '' K' → ∀ v, s z v = 0)
    (hs_cd : ∀ l j, ContDiffOn ℝ ∞ (H.target s l i j) (H.core i)) :
    SmoothForm a s := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  have hS_closed : IsClosed ((H.coord i).symm '' K') :=
    (hK'.image_of_continuousOn ((H.coord i).continuousOn_symm.mono
      (hK'c.trans (subset_closure.trans (H.compact i).2)))).isClosed
  refine ⟨hs_form, H, fun l' i' j' y' hy' => ?_⟩
  have hy'_D : y' ∈ chartDomain H i' := (core_relCompact_chartDomain H i').2 (subset_closure hy')
  set z' := (H.coord i').symm y'
  by_cases hz' : z' ∈ (H.coord i).symm '' K'
  · obtain ⟨y, hyK, hyz⟩ := hz'
    have hy_src : z' ∈ (H.coord i).source := by
      rw [← hyz]; exact (H.coord i).map_target ((H.compact i).2 (subset_closure (hK'c hyK)))
    have hy_eq : H.coord i z' = y := by
      rw [← hyz]; exact (H.coord i).right_inv ((H.compact i).2 (subset_closure (hK'c hyK)))
    have hy'_ov : y' ∈ overlapDomain H H i i' := ⟨hy'_D.1, hy_src, hy_eq ▸ hK'c hyK, hy'_D.2⟩
    let φ : PlaneCoord → PlaneCoord := fun u => H.coord i ((H.coord i').symm u)
    have hφ_cd : ContDiffAt ℝ ∞ φ y' := contMDiffAt_iff_contDiffAt.1 <|
      ((H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hy_src)).comp y'
        ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hy'_D.1))
    have hφy : φ y' ∈ H.core i := by
      change H.coord i z' ∈ H.core i; rw [hy_eq]; exact hK'c hyK
    have hsum : ContDiffAt ℝ ∞ (fun u => ∑ q : Fin 2 × Fin H.dim,
        targetTransMatrix H H i i' u (l', j') q * H.target s q.1 i q.2 (φ u)) y' :=
      ContDiffAt.sum fun q _ =>
        ((targetTransMatrix_contDiffOn H H i i' (l', j') q).contDiffAt
          ((isOpen_overlapDomain H H i i').mem_nhds hy'_ov)).mul
          (ContDiffAt.comp (g := H.target s q.1 i q.2) y'
            ((hs_cd q.1 q.2).contDiffAt ((H.isOpen i).mem_nhds hφy)) hφ_cd)
    refine (hsum.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_overlapDomain H H i i').mem_nhds hy'_ov] with u hu
    exact target_eq_mulVec H H i i' (fun z => (hs_form z).1) hu l' j'
  · have hopen : IsOpen ((H.coord i').target ∩ (H.coord i').symm ⁻¹' ((H.coord i).symm '' K')ᶜ) :=
      (H.coord i').continuousOn_symm.isOpen_inter_preimage (H.coord i').open_target hS_closed.isOpen_compl
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [hopen.mem_nhds ⟨hy'_D.1, hz'⟩] with u hu
    simp only [Cover.target, Cover.components, hs_supp _ hu.2, map_zero, Pi.zero_apply]

set_option maxHeartbeats 600000 in
/-- Approximate one partition piece `χ • ζ` by a smooth form in `formNorm H k p`. -/
theorem approx_form_piece (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    (χ : a.domain.curve.N → ℝ) (K : Set PlaneCoord) (i : Fin H.count)
    (hχ_cd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hK_comp : IsCompact K) (hK_core : K ⊆ H.core i)
    (hχ_supp : ∀ z, χ z ≠ 0 → z ∈ (H.coord i).source ∧ H.coord i z ∈ K)
    {ζ : NormalizedSections J a.domain a.u} (hζ : SobolevForm H k p ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : NormalizedSections J a.domain a.u, SmoothForm a η ∧
      formNorm H k p (η - (fun z v => χ z • ζ z v : NormalizedSections J a.domain a.u)) < ε := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  let sᵢ : NormalizedSections J a.domain a.u := fun z v => χ z • ζ z v
  have hsᵢ_form : Vertical.Form a sᵢ := fun z => by
    obtain ⟨⟨L, hL⟩, hanti⟩ := hζ.1 z
    refine ⟨⟨χ z • L, funext fun v => by simp [sᵢ, hL]⟩, fun v => ?_⟩
    simp only [sᵢ, hanti v, _root_.map_smul, smul_neg]
  have hsᵢ_supp : ∀ z, z ∉ (H.coord i).symm '' K → ∀ v, sᵢ z v = 0 := fun z hz v => by
    by_cases hχ0 : χ z = 0
    · simp [sᵢ, hχ0]
    · obtain ⟨hzs, hyK⟩ := hχ_supp z hχ0
      exact absurd ⟨H.coord i z, hyK, (H.coord i).left_inv hzs⟩ hz
  have hsᵢ_sob_i : ∀ l j, IsChartSobolev (H.core i) (k - 1) p' (H.target sᵢ l i j) := by
    have hM_cd : ∀ r : ℕ, ContDiffOn ℝ r (fun y (_ _ : Unit) => χ ((H.coord i).symm y)) (H.coord i).target :=
      fun r => contDiffOn_pi.2 fun _ => contDiffOn_pi.2 fun _ => fun y hy =>
        ((contMDiffAt_iff_contDiffAt.1 ((hχ_cd _).comp y ((H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy)))).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
    obtain ⟨_, _, hmul⟩ := chartCalculus.2.2.1 Unit (H.coord i).target (H.coord i).open_target
      (fun y _ _ => χ ((H.coord i).symm y)) hM_cd (k - 1) p' hp (H.core i) (H.isOpen i) (H.compact i)
    intro l j
    have heq : (fun y => Matrix.mulVec (fun (_ _ : Unit) => χ ((H.coord i).symm y))
        (fun _ => H.target ζ l i j y) ()) = H.target sᵢ l i j := funext fun y => by
      simp [Matrix.mulVec, dotProduct, sᵢ, Cover.target, Cover.components, _root_.map_smul]
    exact heq ▸ (hmul (fun y _ => H.target ζ l i j y) (fun _ => hζ.2 l i j)).1 ()
  have hmoll : ∀ q : Fin 2 × Fin H.dim, ∃ (K' : Set PlaneCoord) (ε₀ : ℝ),
      IsCompact K' ∧ K' ⊆ H.core i ∧ 0 < ε₀ ∧
      (∀ δ ∈ Set.Ioo 0 ε₀, ∀ y ∉ K', mollify (H.core i) δ (H.target sᵢ q.1 i q.2) y = 0) ∧
      Tendsto (fun δ => chartSobolevNorm (H.core i) (k - 1) p'
        (fun y => mollify (H.core i) δ (H.target sᵢ q.1 i q.2) y - H.target sᵢ q.1 i q.2 y))
        (𝓝[>] 0) (𝓝 0) := fun q =>
    mollify_tendsto_sobolevNorm (H.isOpen i) hK_comp hK_core hp (hsᵢ_sob_i q.1 q.2) fun y hy hyK => by
      have hz : (H.coord i).symm y ∉ (H.coord i).symm '' K := by
        rintro ⟨y₀, hy₀K, heq⟩
        have h1 : y₀ = y := by
          have := congrArg (H.coord i) heq
          rwa [(H.coord i).right_inv ((H.compact i).2 (subset_closure (hK_core hy₀K))),
            (H.coord i).right_inv ((H.compact i).2 (subset_closure hy))] at this
        exact hyK (h1 ▸ hy₀K)
      simp only [Cover.target, Cover.components, hsᵢ_supp _ hz, map_zero, Pi.zero_apply]
  choose K' ε₀ hK'_comp hK'_core hε₀ hK'_zero htend using hmoll
  let K_big : Set PlaneCoord := K ∪ ⋃ q : Fin 2 × Fin H.dim, K' q
  have hK_big_comp : IsCompact K_big := hK_comp.union (isCompact_iUnion hK'_comp)
  have hK_big_core : K_big ⊆ H.core i := Set.union_subset hK_core (Set.iUnion_subset hK'_core)
  choose Ctr hCtr_pos hCtr using fun i' => supported_target_norm_le H i i' hK_big_comp hK_big_core (k - 1) hp
  have hAP_cd : ∀ r : ℕ, ContDiffOn ℝ r (fun y p q => antiProjMatrix H i y p q) (chartDomain H i) :=
    fun r => contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q =>
      (antiProjMatrix_contDiffOn H i p q).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨Cap, hCap_pos, hAP_mul⟩ := chartCalculus.2.2.1 (Fin 2 × Fin H.dim) (chartDomain H i)
    (isOpen_chartDomain H i) (antiProjMatrix H i) hAP_cd (k - 1) p' hp (H.core i) (H.isOpen i)
    (core_relCompact_chartDomain H i)
  let B : ℝ := 2 * (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') * Cap + 1
  have hB_pos : 0 < B := by
    have := Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) => (hCtr_pos i').le; positivity
  have htend_sum : Tendsto (fun δ => ∑ q : Fin 2 × Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p'
      (fun y => mollify (H.core i) δ (H.target sᵢ q.1 i q.2) y - H.target sᵢ q.1 i q.2 y))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ fun q _ => htend q
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ q, δ < ε₀ q) ∧
      (∑ q : Fin 2 × Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p'
        (fun y => mollify (H.core i) δ (H.target sᵢ q.1 i q.2) y - H.target sᵢ q.1 i q.2 y)) < ε / B := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q : Fin 2 × Fin H.dim, δ < ε₀ q :=
      Filter.eventually_all.2 fun q => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hε₀ q))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∑ q : Fin 2 × Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p'
        (fun y => mollify (H.core i) δ (H.target sᵢ q.1 i q.2) y - H.target sᵢ q.1 i q.2 y)) < ε / B :=
      htend_sum.eventually (Iio_mem_nhds (div_pos hε hB_pos))
    exact h1.and h2
  obtain ⟨δ, ⟨hδ_lt, hδ_bd⟩, hδ_pos⟩ := (hsmall.and self_mem_nhdsWithin).exists
  let g : Fin 2 → Fin H.dim → PlaneCoord → ℝ := fun l j => mollify (H.core i) δ (H.target sᵢ l i j)
  have hg_cd : ∀ l j, ContDiff ℝ ∞ (g l j) := fun l j => contDiff_infty.2 fun r =>
    mollify_contDiff (H.core i) (H.isOpen i) δ hδ_pos (H.target sᵢ l i j)
      (by obtain ⟨G, hG⟩ := hsᵢ_sob_i l j; have h00 : (0, 0) ∈ chartMultiIndices (k - 1) := by simp [chartMultiIndices]
          exact locallyIntegrableOn_of_locallyIntegrable_restrict
            (((hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm).locallyIntegrable hp.1.le)) r
  have hg_supp : ∀ l j, ∀ y ∉ K_big, g l j y = 0 := fun l j y hy =>
    hK'_zero (l, j) δ ⟨hδ_pos, hδ_lt (l, j)⟩ y fun hy' => hy (Set.subset_union_right (Set.mem_iUnion.2 ⟨(l, j), hy'⟩))
  let Lᵢ := reconstructSection H i g
  let ηᵢ := antiProj Lᵢ
  have hηᵢ_form : Vertical.Form a ηᵢ := antiProj_form (reconstructSection_linear H i g)
  have hηᵢ_supp : ∀ z, z ∉ (H.coord i).symm '' K_big → ∀ v, ηᵢ z v = 0 := fun z hz =>
    antiProj_supp (reconstructSection_supp H i hK_big_core hg_supp hz)
  have hηᵢ_cd : ∀ l j, ContDiffOn ℝ ∞ (H.target ηᵢ l i j) (H.core i) := fun l j y hy => by
    have hsum : ContDiffAt ℝ ∞ (fun u => ∑ q : Fin 2 × Fin H.dim,
        antiProjMatrix H i u (l, j) q * g q.1 q.2 u) y :=
      ContDiffAt.sum fun q _ =>
        ((antiProjMatrix_contDiffOn H i (l, j) q).contDiffAt
          ((isOpen_chartDomain H i).mem_nhds ((core_relCompact_chartDomain H i).2 (subset_closure hy)))).mul
          (hg_cd q.1 q.2).contDiffAt
    refine (hsum.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(H.isOpen i).mem_nhds hy] with u hu
    rw [target_antiProj_eq_mulVec H i (reconstructSection_linear H i g) hu l j]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => by rw [target_reconstructSection H i g hu q.1 q.2]
  refine ⟨ηᵢ, smoothForm_of_chart_supported H i hK_big_comp hK_big_core hηᵢ_form hηᵢ_supp hηᵢ_cd, ?_⟩
  let dᵢ : NormalizedSections J a.domain a.u := fun z v => Lᵢ z v - sᵢ z v
  have hdᵢ_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      dᵢ z = ⇑L := fun z => by
    obtain ⟨L₁, hL₁⟩ := reconstructSection_linear H i g z
    obtain ⟨L₂, hL₂⟩ := (hsᵢ_form z).1
    exact ⟨L₁ - L₂, funext fun v => by simp [dᵢ, Lᵢ, hL₁, hL₂]⟩
  have hdiff_eq : ηᵢ - sᵢ = antiProj dᵢ := funext fun z => funext fun v => by
    have hs : sᵢ z v = antiProj sᵢ z v := congrFun (congrFun (antiProj_eq_self hsᵢ_form).symm z) v
    change ηᵢ z v - sᵢ z v = _; rw [hs]; simp only [ηᵢ, antiProj, dᵢ, map_sub]; module
  have hdiff_supp : ∀ z, z ∉ (H.coord i).symm '' K_big → ∀ v, antiProj dᵢ z v = 0 := fun z hz =>
    antiProj_supp fun v => by
      simp [dᵢ, Lᵢ, reconstructSection_supp H i hK_big_core hg_supp hz v,
        hsᵢ_supp z (fun h => hz (Set.image_mono Set.subset_union_left h)) v]
  have hdᵢ_ae : ∀ q : Fin 2 × Fin H.dim, (fun y => H.target dᵢ q.1 i q.2 y) =ᵐ[volume.restrict (H.core i)]
      fun y => g q.1 q.2 y - H.target sᵢ q.1 i q.2 y := fun q =>
    (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
      simp only [Cover.target, Cover.components, dᵢ, Lᵢ, map_sub, Pi.sub_apply]
      rw [← target_reconstructSection H i g hy q.1 q.2]; rfl)
  have hdᵢ_sob : IsChartSobolevVec (H.core i) (k - 1) p' (fun y (q : Fin 2 × Fin H.dim) => H.target dᵢ q.1 i q.2 y) :=
    fun q => (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _ (hdᵢ_ae q).symm
      (isChartSobolev_sub (H.isOpen i) hp
        (isChartSobolev_of_contDiffOn isOpen_univ (H.isOpen i) ⟨(H.compact i).1, Set.subset_univ _⟩ hp
          ((hg_cd q.1 q.2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn).1
        (hsᵢ_sob_i q.1 q.2))).1
  obtain ⟨hap_sob, hap_le⟩ := hAP_mul (fun y q => H.target dᵢ q.1 i q.2 y) hdᵢ_sob
  have hap_eq : ∀ q : Fin 2 × Fin H.dim,
      (fun y => (antiProjMatrix H i y).mulVec (fun r => H.target dᵢ r.1 i r.2 y) q) =ᵐ[volume.restrict (H.core i)]
        H.target (antiProj dᵢ) q.1 i q.2 := fun q =>
    (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy =>
      (target_antiProj_eq_mulVec H i hdᵢ_lin hy q.1 q.2).symm)
  have hap_sob_i : ∀ l j, IsChartSobolev (H.core i) (k - 1) p' (H.target (antiProj dᵢ) l i j) :=
    fun l j => (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _ (hap_eq (l, j)) (hap_sob (l, j))).1
  set S_moll : ℝ := ∑ q : Fin 2 × Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (fun y => g q.1 q.2 y - H.target sᵢ q.1 i q.2 y)
  have hS_nn : 0 ≤ S_moll := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hap_sum : ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj dᵢ) l i j) ≤ Cap * S_moll := by
    rw [← Fintype.sum_prod_type (f := fun q : Fin 2 × Fin H.dim =>
      chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj dᵢ) q.1 i q.2))]
    have h1 : ∑ q : Fin 2 × Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj dᵢ) q.1 i q.2) =
        chartSobolevNormVec (H.core i) (k - 1) p' (fun y => (antiProjMatrix H i y).mulVec (fun r => H.target dᵢ r.1 i r.2 y)) :=
      Finset.sum_congr rfl fun q _ => (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _ (hap_eq q) (hap_sob q)).2.2.symm
    have h2 : chartSobolevNormVec (H.core i) (k - 1) p' (fun y (q : Fin 2 × Fin H.dim) => H.target dᵢ q.1 i q.2 y) = S_moll :=
      Finset.sum_congr rfl fun (q : Fin 2 × Fin H.dim) _ =>
        (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _ (hdᵢ_ae q) (hdᵢ_sob q)).2.2
    rw [h1, ← h2]; exact hap_le
  rw [hdiff_eq]
  calc formNorm H k p (antiProj dᵢ)
      ≤ ∑ _l' : Fin 2, ∑ i' : Fin H.count, ∑ _j' : Fin H.dim,
          Ctr i' * (∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj dᵢ) l i j)) :=
        Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ =>
          (hCtr i' (antiProj dᵢ) (fun z => (antiProj_form hdᵢ_lin z).1) hdiff_supp hap_sob_i l' j').2
    _ = 2 * (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') *
          (∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj dᵢ) l i j)) := by
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ 2 * (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') * (Cap * S_moll) :=
        mul_le_mul_of_nonneg_left hap_sum (by have := Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) => (hCtr_pos i').le; positivity)
    _ ≤ B * S_moll := by dsimp only [B]; nlinarith
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hδ_bd hB_pos
    _ = ε := mul_div_cancel₀ ε hB_pos.ne'

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
