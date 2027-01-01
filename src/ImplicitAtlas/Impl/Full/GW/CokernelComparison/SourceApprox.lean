import ImplicitAtlas.Impl.Full.GW.CokernelComparison.SourcePiece
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.BumpSpan
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

/-!
# Density of smooth node-matched directions in `SobolevDirection H k p`

For `AdmissibleExponents k p` (`1 ≤ k, 1 < p, 2 < k * p`), mollifies a `W^{k,p}` section on the
normalization `N` and corrects the finitely many node discrepancies using fixed smooth bumps,
obtaining smooth directions arbitrarily close in `directionNorm H k p`.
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
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

abbrev NormSec (a : ThickenedMap J β α) :=
  ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z))

theorem norm_zero_chart {U : Set PlaneCoord} (hU : IsOpen U) (k : ℕ) {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) : chartSobolevNorm U k p (fun _ => (0 : ℝ)) = 0 :=
  chartNorm_zero U hU k p hp

/-- Approximate a Sobolev direction on `N` by a smooth section (not yet node-matched). -/
theorem approx_sec_on_N (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {v : Directions a} (hv : SobolevDirection H k p v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : NormSec a, (∀ i j, ContDiffOn ℝ ∞ (H.components s i j) (H.core i)) ∧
      (∀ i j, IsChartSobolev (H.core i) k (ENNReal.ofReal p)
        (H.components (fun z => s z - v (a.domain.curve.ν z)) i j)) ∧
      H.norm k p (H.components (fun z => s z - v (a.domain.curve.ν z))) < δ := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  obtain ⟨χ, K, hχ_cd, hK_comp, hK_core, hχ_supp, hχ_sum⟩ := exists_smooth_partition_of_unity H
  let δi : ℝ := δ / ((H.count : ℝ) + 1)
  have hδi : 0 < δi := by positivity
  have hpiece : ∀ i : Fin H.count, ∃ sᵢ : NormSec a,
      (∀ i' j', ContDiffOn ℝ ∞ (H.components sᵢ i' j') (H.core i')) ∧
      (∀ i' j', IsChartSobolev (H.core i') k p' (H.components (fun z => sᵢ z - χ i z • v (a.domain.curve.ν z)) i' j')) ∧
      H.norm k p (H.components (fun z => sᵢ z - χ i z • v (a.domain.curve.ν z))) < δi := by
    intro i
    let vi : NormSec a := fun z => χ i z • v (a.domain.curve.ν z)
    have hvi_supp : ∀ z, z ∉ (H.coord i).symm '' K i → vi z = 0 := fun z hz => by
      by_cases h0 : χ i z = 0
      · simp [vi, h0]
      · obtain ⟨hzs, hyK⟩ := hχ_supp i z h0
        exact absurd ⟨H.coord i z, hyK, (H.coord i).left_inv hzs⟩ hz
    have hvi_sob : ∀ j, IsChartSobolev (H.core i) k p' (H.components vi i j) := by
      have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y (_ _ : Unit) => χ i ((H.coord i).symm y)) (H.coord i).target :=
        fun r => contDiffOn_pi.2 fun _ => contDiffOn_pi.2 fun _ => fun y hy =>
          ((contMDiffAt_iff_contDiffAt.1 ((hχ_cd i _).comp y ((H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy)))).of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
      obtain ⟨_, _, hmul⟩ := chartCalculus.2.2.1 Unit (H.coord i).target (H.coord i).open_target
        (fun y _ _ => χ i ((H.coord i).symm y)) hM k p' hp (H.core i) (H.isOpen i) (H.compact i)
      intro j
      have heq : (fun y => Matrix.mulVec (fun (_ _ : Unit) => χ i ((H.coord i).symm y))
          (fun _ => H.source v i j y) ()) = H.components vi i j := funext fun y => by
        simp [Matrix.mulVec, dotProduct, vi, Cover.source, Cover.components, _root_.map_smul]
      exact heq ▸ (hmul (fun y _ => H.source v i j y) (fun _ => (hv i j).1)).1 ()
    have hmoll : ∀ j : Fin H.dim, ∃ (K' : Set PlaneCoord) (ε₀ : ℝ),
        IsCompact K' ∧ K' ⊆ H.core i ∧ 0 < ε₀ ∧
        (∀ t ∈ Set.Ioo 0 ε₀, ∀ y ∉ K', mollify (H.core i) t (H.components vi i j) y = 0) ∧
        Tendsto (fun t => chartSobolevNorm (H.core i) k p'
          (fun y => mollify (H.core i) t (H.components vi i j) y - H.components vi i j y))
          (𝓝[>] 0) (𝓝 0) := fun j =>
      mollify_tendsto_sobolevNorm (H.isOpen i) (hK_comp i) (hK_core i) hp (hvi_sob j) fun y hy hyK => by
        have hz : (H.coord i).symm y ∉ (H.coord i).symm '' K i := by
          rintro ⟨y₀, hy₀K, heq⟩
          have h1 : y₀ = y := by
            have := congrArg (H.coord i) heq
            rwa [(H.coord i).right_inv ((H.compact i).2 (subset_closure (hK_core i hy₀K))),
              (H.coord i).right_inv ((H.compact i).2 (subset_closure hy))] at this
          exact hyK (h1 ▸ hy₀K)
        simp only [Cover.components, hvi_supp _ hz, map_zero, Pi.zero_apply]
    choose K' ε₀ hK'_comp hK'_core hε₀ hK'_zero htend using hmoll
    let K_big : Set PlaneCoord := K i ∪ ⋃ j : Fin H.dim, K' j
    have hK_big_comp : IsCompact K_big := (hK_comp i).union (isCompact_iUnion hK'_comp)
    have hK_big_core : K_big ⊆ H.core i := Set.union_subset (hK_core i) (Set.iUnion_subset hK'_core)
    choose Ctr hCtr_pos hCtr using fun i' => supported_dir_norm_le H i i' hK_big_comp hK_big_core k hp
    let B : ℝ := (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') + 1
    have hB_pos : 0 < B := by
      have := Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) => (hCtr_pos i').le; positivity
    have htend_sum : Tendsto (fun t => ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p'
        (fun y => mollify (H.core i) t (H.components vi i j) y - H.components vi i j y)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ fun j _ => htend j
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ j, t < ε₀ j) ∧
        (∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p'
          (fun y => mollify (H.core i) t (H.components vi i j) y - H.components vi i j y)) < δi / B :=
      (Filter.eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hε₀ j))).and
        (htend_sum.eventually (Iio_mem_nhds (div_pos hδi hB_pos)))
    obtain ⟨t, ⟨ht_lt, ht_bd⟩, ht_pos⟩ := (hsmall.and self_mem_nhdsWithin).exists
    let g : Fin H.dim → PlaneCoord → ℝ := fun j => mollify (H.core i) t (H.components vi i j)
    have hg_cd : ∀ j, ContDiff ℝ ∞ (g j) := fun j => contDiff_infty.2 fun r =>
      mollify_contDiff (H.core i) (H.isOpen i) t ht_pos (H.components vi i j)
        (by obtain ⟨G, hG⟩ := hvi_sob j; have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
            exact locallyIntegrableOn_of_locallyIntegrable_restrict
              (((hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm).locallyIntegrable hp.1.le)) r
    have hg_supp : ∀ j, ∀ y ∉ K_big, g j y = 0 := fun j y hy =>
      hK'_zero j t ⟨ht_pos, ht_lt j⟩ y fun hy' => hy (Set.subset_union_right (Set.mem_iUnion.2 ⟨j, hy'⟩))
    let sᵢ : NormSec a := reconstructDir H i g
    have hsᵢ_cd : ∀ i' j', ContDiffOn ℝ ∞ (H.components sᵢ i' j') (H.core i') :=
      smooth_sec_of_chart_supported H i hK_big_comp hK_big_core (fun z hz => reconstructDir_supp H i hg_supp hz) fun j =>
        ((hg_cd j).contDiffOn.mono (Set.subset_univ _)).congr fun y hy => components_reconstructDir H i g hy j
    let dᵢ : NormSec a := fun z => sᵢ z - vi z
    have hdᵢ_supp : ∀ z, z ∉ (H.coord i).symm '' K_big → dᵢ z = 0 := fun z hz => by
      simp [dᵢ, sᵢ, reconstructDir_supp H i hg_supp hz, hvi_supp z (fun h => hz (Set.image_mono Set.subset_union_left h))]
    have hdᵢ_ae : ∀ j, H.components dᵢ i j =ᵐ[volume.restrict (H.core i)] fun y => g j y - H.components vi i j y :=
      fun j => (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
        simp only [Cover.components, dᵢ, map_sub, Pi.sub_apply]
        rw [← components_reconstructDir H i g hy j]; rfl)
    have hdᵢ_sob_i : ∀ j, IsChartSobolev (H.core i) k p' (H.components dᵢ i j) := fun j =>
      (chartCalculus.1 (H.core i) (H.isOpen i) k p' hp _ _ (hdᵢ_ae j).symm
        (isChartSobolev_sub (H.isOpen i) hp
          (isChartSobolev_of_contDiffOn isOpen_univ (H.isOpen i) ⟨(H.compact i).1, Set.subset_univ _⟩ hp
            ((hg_cd j).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn).1
          (hvi_sob j))).1
    have hnorm_eq : ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p' (H.components dᵢ i j) =
        ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p' (fun y => g j y - H.components vi i j y) :=
      Finset.sum_congr rfl fun j _ =>
        (chartCalculus.1 (H.core i) (H.isOpen i) k p' hp _ _ (hdᵢ_ae j) (hdᵢ_sob_i j)).2.2
    refine ⟨sᵢ, hsᵢ_cd, fun i' j' => (hCtr i' dᵢ hdᵢ_supp hdᵢ_sob_i j').1, ?_⟩
    set S_m := ∑ j : Fin H.dim, chartSobolevNorm (H.core i) k p' (fun y => g j y - H.components vi i j y)
    have hS_nn : 0 ≤ S_m := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    calc H.norm k p (H.components dᵢ)
        ≤ ∑ i' : Fin H.count, ∑ _j' : Fin H.dim, Ctr i' * S_m :=
          Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ =>
            hnorm_eq ▸ (hCtr i' dᵢ hdᵢ_supp hdᵢ_sob_i j').2
      _ = (H.dim : ℝ) * (∑ i' : Fin H.count, Ctr i') * S_m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ B * S_m := by dsimp only [B]; nlinarith
      _ < B * (δi / B) := mul_lt_mul_of_pos_left ht_bd hB_pos
      _ = δi := mul_div_cancel₀ δi hB_pos.ne'
  choose sᵢ hsᵢ_cd hsᵢ_sob hsᵢ_bd using hpiece
  let s : NormSec a := fun z => ∑ i : Fin H.count, sᵢ i z
  have hs_cd : ∀ i' j', ContDiffOn ℝ ∞ (H.components s i' j') (H.core i') := fun i' j' => by
    have heq : H.components s i' j' = fun y => ∑ i : Fin H.count, H.components (sᵢ i) i' j' y :=
      funext fun y => by simp [Cover.components, s, map_sum, Finset.sum_apply]
    rw [heq]; exact ContDiffOn.sum fun i _ => hsᵢ_cd i i' j'
  have hsub : (fun z => s z - v (a.domain.curve.ν z)) = fun z => ∑ i : Fin H.count, (sᵢ i z - χ i z • v (a.domain.curve.ν z)) :=
    funext fun z => by
      dsimp only [s]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hχ_sum z, one_smul]
  have htri : ∀ t : Finset (Fin H.count),
      (∀ i' j', IsChartSobolev (H.core i') k p' (H.components (fun z => ∑ i ∈ t, (sᵢ i z - χ i z • v (a.domain.curve.ν z))) i' j')) ∧
      H.norm k p (H.components (fun z => ∑ i ∈ t, (sᵢ i z - χ i z • v (a.domain.curve.ν z)))) ≤
        ∑ i ∈ t, H.norm k p (H.components (fun z => sᵢ i z - χ i z • v (a.domain.curve.ν z))) := by
    intro t; classical
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun i' j' => by
          have h0 : H.components (fun _ => (0 : V)) i' j' = fun _ => 0 := funext (components_zero H i' j')
          simp only [Finset.sum_empty]
          rw [show H.components (fun z => (0 : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))) i' j' =
            fun _ => 0 from h0]
          exact ⟨_, zeroJet _ _ _⟩,
        le_of_eq (Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => by
          have h0 : H.components (fun _ => (0 : V)) i' j' = fun _ => 0 := funext (components_zero H i' j')
          simp only [Finset.sum_empty]
          rw [show H.components (fun z => (0 : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))) i' j' =
            fun _ => 0 from h0]
          exact norm_zero_chart (H.isOpen i') k hp)⟩
    | @insert i₀ t hi₀ ih =>
      have hsplit : ∀ i' j', H.components (fun z => ∑ i ∈ insert i₀ t, (sᵢ i z - χ i z • v (a.domain.curve.ν z))) i' j' =
          fun y => H.components (fun z => sᵢ i₀ z - χ i₀ z • v (a.domain.curve.ν z)) i' j' y +
            H.components (fun z => ∑ i ∈ t, (sᵢ i z - χ i z • v (a.domain.curve.ν z))) i' j' y := fun i' j' =>
        funext fun y => by simp only [Cover.components, Finset.sum_insert hi₀, map_add, Pi.add_apply]
      refine ⟨fun i' j' => by
          rw [hsplit i' j']
          obtain ⟨G₁, hG₁⟩ := hsᵢ_sob i₀ i' j'; obtain ⟨G₂, hG₂⟩ := ih.1 i' j'
          exact ⟨_, addJet (H.core i') (H.isOpen i') k p' hp _ _ G₁ G₂ hG₁ hG₂⟩, ?_⟩
      rw [Finset.sum_insert hi₀]
      have hle : H.norm k p (H.components (fun z => ∑ i ∈ insert i₀ t, (sᵢ i z - χ i z • v (a.domain.curve.ν z)))) ≤
          H.norm k p (H.components (fun z => sᵢ i₀ z - χ i₀ z • v (a.domain.curve.ν z))) +
          H.norm k p (H.components (fun z => ∑ i ∈ t, (sᵢ i z - χ i z • v (a.domain.curve.ν z)))) := by
        unfold Cover.norm; simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => ?_
        rw [hsplit i' j']
        exact chartNorm_add_le (H.core i') (H.isOpen i') k p' hp _ _ (hsᵢ_sob i₀ i' j') (ih.1 i' j')
      exact hle.trans (add_le_add_left ih.2 _)
  refine ⟨s, hs_cd, ?_, ?_⟩
  · rw [hsub]; exact (htri Finset.univ).1
  rw [hsub]
  calc H.norm k p (H.components (fun z => ∑ i, (sᵢ i z - χ i z • v (a.domain.curve.ν z))))
      ≤ ∑ i : Fin H.count, H.norm k p (H.components (fun z => sᵢ i z - χ i z • v (a.domain.curve.ν z))) := (htri Finset.univ).2
    _ ≤ ∑ _i : Fin H.count, δi := Finset.sum_le_sum fun i _ => (hsᵢ_bd i).le
    _ = (H.count : ℝ) * (δ / ((H.count : ℝ) + 1)) := by simp [δi]
    _ < δ := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (H.count : ℝ) + 1)]; nlinarith

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
