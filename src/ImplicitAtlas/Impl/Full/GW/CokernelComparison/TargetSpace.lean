import ImplicitAtlas.Impl.Full.GW.CokernelComparison.TargetSpacePiece

/-!
# Closedness of `FormSpace H k p hp`

Combines `formSpace_piece_diff_bound` across a smooth partition of unity to prove that
`FormSpace H k p hp` is sequentially closed (hence complete) in `FormAmbient H k p`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- `FormSpace H k p hp` is closed in `FormAmbient H k p`, hence a Banach space. -/
theorem isClosed_formSpace (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p)) :
    letI := formAmbientGroup H k p hp
    letI := formAmbientSpace H k p hp
    IsClosed (FormSpace H k p hp : Set (FormAmbient H k p)) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  obtain ⟨χ, K, hχ_cd, hK_comp, hK_core, hχ_supp, hχ_sum⟩ := exists_smooth_partition_of_unity H
  refine IsSeqClosed.isClosed fun u x hu_mem hu_lim => ?_
  choose ζ hζ hu_eq using hu_mem
  let g : Fin H.count → Fin 2 → Fin H.dim → PlaneCoord → ℝ := fun i l j => (x (l, i, j)).val
  let piece : Fin H.count → NormalizedSections J a.domain a.u := fun i z v =>
    χ i z • antiProj (reconstructSection H i (g i)) z v
  let ζ_lim : NormalizedSections J a.domain a.u := fun z v => ∑ i : Fin H.count, piece i z v
  have hpiece_form : ∀ i, Vertical.Form a (piece i) := fun i z => by
    have hf := antiProj_form (reconstructSection_linear H i (g i)) z
    obtain ⟨⟨L, hL⟩, hanti⟩ := hf
    refine ⟨⟨χ i z • L, funext fun v => by simp [piece, hL]⟩, fun v => ?_⟩
    simp only [piece, hanti v, _root_.map_smul, smul_neg]
  have hlim_form : Vertical.Form a ζ_lim := by
    intro z
    have h1 : ∀ i, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
        piece i z = ⇑L := fun i => (hpiece_form i z).1
    choose L hL using h1
    refine ⟨⟨∑ i, L i, funext fun v => by simp [ζ_lim, hL]⟩, fun v => ?_⟩
    simp only [ζ_lim, (hpiece_form _ z).2 v, map_sum, Finset.sum_neg_distrib]
  choose Ci hCi hdiff using fun i =>
    formSpace_piece_diff_bound H k hp χ K hχ_cd hK_comp hK_core hχ_supp u x ζ hζ hu_eq i
  have hdiff_sum : ∀ m, (∀ l' i' j', IsChartSobolev (H.core i') (k - 1) p' (H.target (ζ_lim - ζ m) l' i' j')) ∧
      ∀ l' i' j', chartSobolevNorm (H.core i') (k - 1) p' (H.target (ζ_lim - ζ m) l' i' j') ≤
        (∑ i, Ci i) * ‖x - u m‖ := by
    intro m
    have hsub_eq : ζ_lim - ζ m = fun z v => ∑ i : Fin H.count, (piece i z v - χ i z • ζ m z v) :=
      funext fun z => funext fun v => by
        change (∑ i, piece i z v) - ζ m z v = _
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hχ_sum z, one_smul]
    have ht_eq : ∀ l' i' j' y, H.target (ζ_lim - ζ m) l' i' j' y =
        ∑ i : Fin H.count, H.target (fun z v => piece i z v - χ i z • ζ m z v) l' i' j' y := fun l' i' j' y => by
      simp only [Cover.target, Cover.components, hsub_eq, map_sum, Finset.sum_apply]
    have hsum_sob : ∀ (s : Finset (Fin H.count)) (l' : Fin 2) (i' : Fin H.count) (j' : Fin H.dim),
        IsChartSobolev (H.core i') (k - 1) p'
          (fun y => ∑ i ∈ s, H.target (fun z v => piece i z v - χ i z • ζ m z v) l' i' j' y) ∧
        chartSobolevNorm (H.core i') (k - 1) p'
          (fun y => ∑ i ∈ s, H.target (fun z v => piece i z v - χ i z • ζ m z v) l' i' j' y) ≤
          (∑ i ∈ s, Ci i) * ‖x - u m‖ := by
      intro s l' i' j'
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, zero_mul]
        exact ⟨(sob_zero H (k - 1) p i' j').1, le_of_eq (chartNorm_zero (H.core i') (H.isOpen i') (k - 1) p' hp)⟩
      | @insert i₀ s hi₀ ih =>
        simp only [Finset.sum_insert hi₀, add_mul]
        have h1 := (hdiff i₀ m).1 l' i' j'
        have h2 := ih.1
        obtain ⟨G₁, hG₁⟩ := h1; obtain ⟨G₂, hG₂⟩ := h2
        refine ⟨⟨_, addJet (H.core i') (H.isOpen i') (k - 1) p' hp _ _ G₁ G₂ hG₁ hG₂⟩, ?_⟩
        exact (chartNorm_add_le (H.core i') (H.isOpen i') (k - 1) p' hp _ _ ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩).trans
          (add_le_add ((hdiff i₀ m).2 l' i' j') ih.2)
    refine ⟨fun l' i' j' => by rw [show H.target (ζ_lim - ζ m) l' i' j' = _ from funext (ht_eq l' i' j')]; exact (hsum_sob Finset.univ l' i' j').1,
      fun l' i' j' => by rw [show H.target (ζ_lim - ζ m) l' i' j' = _ from funext (ht_eq l' i' j')]; exact (hsum_sob Finset.univ l' i' j').2⟩
  have hlim_sob : SobolevForm H k p ζ_lim := ⟨hlim_form, fun l' i' j' => by
    have heq : H.target ζ_lim l' i' j' = fun y => H.target (ζ_lim - ζ 0) l' i' j' y + H.target (ζ 0) l' i' j' y :=
      funext fun y => by
        have h1 : ζ_lim = (ζ_lim - ζ 0) + ζ 0 := (sub_add_cancel ζ_lim (ζ 0)).symm
        conv_lhs => rw [h1, target_add]
    rw [heq]
    obtain ⟨G₁, hG₁⟩ := (hdiff_sum 0).1 l' i' j'
    obtain ⟨G₂, hG₂⟩ := (hζ 0).2 l' i' j'
    exact ⟨_, addJet (H.core i') (H.isOpen i') (k - 1) p' hp _ _ G₁ G₂ hG₁ hG₂⟩⟩
  refine ⟨ζ_lim, hlim_sob, ?_⟩
  have hconv : Tendsto (fun m => u m) atTop (𝓝 (toFormAmbient H k hp ζ_lim hlim_sob)) := by
    rw [Metric.tendsto_atTop]
    have hnorm0 : Tendsto (fun m => (∑ i, Ci i) * ‖x - u m‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => ‖x - u m‖) atTop (𝓝 0) :=
        (tendsto_iff_dist_tendsto_zero.1 hu_lim).congr fun m => by rw [dist_eq_norm, norm_sub_rev]
      rw [← mul_zero (∑ i, Ci i)]
      exact h0.const_mul (∑ i, Ci i)
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hnorm0) ε hε
    refine ⟨N, fun m hm => ?_⟩
    have hle : dist (u m) (toFormAmbient H k hp ζ_lim hlim_sob) ≤ (∑ i, Ci i) * ‖x - u m‖ := by
      let hsub_sob : SobolevForm H k p (ζ_lim - ζ m) :=
        ⟨(sobolevForm_sub H k (ENNReal.one_lt_ofReal.1 hp.1) hlim_sob (hζ m)).1, (hdiff_sum m).1⟩
      have hsub_amb : toFormAmbient H k hp ζ_lim hlim_sob - toFormAmbient H k hp (ζ m) (hζ m) =
          toFormAmbient H k hp (ζ_lim - ζ m) hsub_sob := by
        have hadd_sob : SobolevForm H k p (ζ_lim - ζ m + ζ m) := by
          simpa only [sub_add_cancel] using hlim_sob
        have h1 := toFormAmbient_add H k hp hsub_sob (hζ m) hadd_sob
        have h2 : toFormAmbient H k hp (ζ_lim - ζ m + ζ m) hadd_sob = toFormAmbient H k hp ζ_lim hlim_sob := by
          funext ⟨l, i, j⟩
          exact (toChartW_eq_iff (hadd_sob.2 l i j) (hlim_sob.2 l i j)).2
            (Eventually.of_forall fun y => by rw [sub_add_cancel])
        rw [h2] at h1
        exact (eq_sub_of_add_eq h1.symm).symm
      have hdist : dist (u m) (toFormAmbient H k hp ζ_lim hlim_sob) =
          ‖toFormAmbient H k hp (ζ_lim - ζ m) hsub_sob‖ := by
        rw [dist_eq_norm, norm_sub_rev, ← hu_eq m, hsub_amb]
      rw [hdist]
      refine (formAmbient_norm_le_iff H k hp _
        (mul_nonneg (Finset.sum_nonneg fun i _ => (hCi i).le) (norm_nonneg _))).2 ?_
      rintro ⟨l', i', j'⟩
      letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen i') hp
      change ‖toChartW ((hdiff_sum m).1 l' i' j')‖ ≤ _
      rw [norm_toChartW (H.isOpen i') hp]
      exact (hdiff_sum m).2 l' i' j'
    have hsum_nn : 0 ≤ ∑ i, Ci i := Finset.sum_nonneg fun i _ => (hCi i).le
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsum_nn (norm_nonneg _))] at hlt
    exact hle.trans_lt hlt
  exact tendsto_nhds_unique hconv hu_lim

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
