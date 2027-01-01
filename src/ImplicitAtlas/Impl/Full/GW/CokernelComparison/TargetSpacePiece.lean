import ImplicitAtlas.Impl.Full.GW.CokernelComparison.TargetSpaceBase

/-!
# Partition-of-unity piece estimate for closedness of `FormSpace`

Proves the uniform per-chart `W^{k-1, p}` norm estimate for each partition-of-unity difference
`piece i - χ i • ζ m` used in `isClosed_formSpace`.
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

set_option maxHeartbeats 600000 in
/-- Uniform per-chart `W^{k-1, p}` estimate for the `i`-th partition piece difference
`χ i • antiProj (reconstructSection H i (g i)) - χ i • ζ m`. -/
theorem formSpace_piece_diff_bound (H : Cover a) (k : ℕ) {p : ℝ}
    (hp : IsSobolevExponent (ENNReal.ofReal p))
    (χ : Fin H.count → a.domain.curve.N → ℝ) (K : Fin H.count → Set PlaneCoord)
    (hχ_cd : letI := a.domain.curve.surface.smooth; ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (χ i))
    (hK_comp : ∀ i, IsCompact (K i)) (hK_core : ∀ i, K i ⊆ H.core i)
    (hχ_supp : ∀ i z, χ i z ≠ 0 → z ∈ (H.coord i).source ∧ H.coord i z ∈ K i)
    (u : ℕ → FormAmbient H k p) (x : FormAmbient H k p)
    (ζ : ℕ → NormalizedSections J a.domain a.u)
    (hζ : ∀ m, SobolevForm H k p (ζ m))
    (hu_eq : ∀ m, toFormAmbient H k hp (ζ m) (hζ m) = u m)
    (i : Fin H.count) :
    letI := formAmbientGroup H k p hp
    letI := formAmbientSpace H k p hp
    let g : Fin H.count → Fin 2 → Fin H.dim → PlaneCoord → ℝ := fun i' l j => (x (l, i', j)).val
    let piece : Fin H.count → NormalizedSections J a.domain a.u := fun i' z v =>
      χ i' z • antiProj (reconstructSection H i' (g i')) z v
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∀ l' i' j', IsChartSobolev (H.core i') (k - 1) (ENNReal.ofReal p)
        (H.target (fun z v => piece i z v - χ i z • ζ m z v) l' i' j')) ∧
      ∀ l' i' j', chartSobolevNorm (H.core i') (k - 1) (ENNReal.ofReal p)
        (H.target (fun z v => piece i z v - χ i z • ζ m z v) l' i' j') ≤ C * ‖x - u m‖ := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  letI := formAmbientGroup H k p hp
  letI := formAmbientSpace H k p hp
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  let g : Fin H.count → Fin 2 → Fin H.dim → PlaneCoord → ℝ := fun i' l j => (x (l, i', j)).val
  let piece : Fin H.count → NormalizedSections J a.domain a.u := fun i' z v =>
    χ i' z • antiProj (reconstructSection H i' (g i')) z v
  choose Ctr hCtr_pos hCtr using fun i' => supported_target_norm_le H i i' (hK_comp i) (hK_core i) (k - 1) hp
  have hAP_cd : ∀ r : ℕ, ContDiffOn ℝ r (fun y p q => antiProjMatrix H i y p q) (chartDomain H i) :=
    fun r => contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q =>
      (antiProjMatrix_contDiffOn H i p q).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨Cap, hCap_pos, hAP_mul⟩ := chartCalculus.2.2.1 (Fin 2 × Fin H.dim) (chartDomain H i)
    (isOpen_chartDomain H i) (antiProjMatrix H i) hAP_cd (k - 1) p' hp (H.core i) (H.isOpen i)
    (core_relCompact_chartDomain H i)
  have hχM_cd : ∀ r : ℕ, ContDiffOn ℝ r (fun y (_ _ : Unit) => χ i ((H.coord i).symm y)) (H.coord i).target :=
    fun r => contDiffOn_pi.2 fun _ => contDiffOn_pi.2 fun _ => fun y hy =>
      ((contMDiffAt_iff_contDiffAt.1 ((hχ_cd i _).comp y ((H.inv i).contMDiffAt ((H.coord i).open_target.mem_nhds hy)))).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  obtain ⟨Cχ, hCχ_pos, hχ_mul⟩ := chartCalculus.2.2.1 Unit (H.coord i).target (H.coord i).open_target
    (fun y _ _ => χ i ((H.coord i).symm y)) hχM_cd (k - 1) p' hp (H.core i) (H.isOpen i) (H.compact i)
  let Cmax : ℝ := ∑ i' : Fin H.count, Ctr i' + 1
  have hCmax_pos : 0 < Cmax := by
    have : 0 ≤ ∑ i' : Fin H.count, Ctr i' := Finset.sum_nonneg fun i' _ => (hCtr_pos i').le
    dsimp only [Cmax]; linarith
  refine ⟨Cmax * Cχ * Cap * (2 * H.dim + 1), by positivity, fun m => ?_⟩
  let d : NormalizedSections J a.domain a.u := fun z v => reconstructSection H i (g i) z v - ζ m z v
  let δ : NormalizedSections J a.domain a.u := fun z v => piece i z v - χ i z • ζ m z v
  have hδ_eq : δ = fun z v => χ i z • antiProj d z v := funext fun z => funext fun v => by
    have hs : antiProj (ζ m) z v = ζ m z v := congrFun (congrFun (antiProj_eq_self (hζ m).1) z) v
    have hsub_ap : antiProj (reconstructSection H i (g i)) z v - antiProj (ζ m) z v = antiProj d z v := by
      simp only [antiProj, d, map_sub]; module
    calc δ z v = χ i z • antiProj (reconstructSection H i (g i)) z v - χ i z • antiProj (ζ m) z v := by
          simp only [δ, piece, hs]
      _ = χ i z • (antiProj (reconstructSection H i (g i)) z v - antiProj (ζ m) z v) := (smul_sub _ _ _).symm
      _ = χ i z • antiProj d z v := by rw [hsub_ap]
  have hd_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      d z = ⇑L := fun z => by
    obtain ⟨L₁, hL₁⟩ := reconstructSection_linear H i (g i) z
    obtain ⟨L₂, hL₂⟩ := ((hζ m).1 z).1
    exact ⟨L₁ - L₂, funext fun v => by simp [d, hL₁, hL₂]⟩
  have hδ_lin : ∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
      δ z = ⇑L := fun z => by
    obtain ⟨L, hL⟩ := (antiProj_form hd_lin z).1
    exact ⟨χ i z • L, funext fun v => by simp [hδ_eq, hL]⟩
  have hδ_supp : ∀ z, z ∉ (H.coord i).symm '' K i → ∀ v, δ z v = 0 := fun z hz v => by
    have hχ0 : χ i z = 0 := by
      by_contra hne
      obtain ⟨hzs, hyK⟩ := hχ_supp i z hne
      exact hz ⟨H.coord i z, hyK, (H.coord i).left_inv hzs⟩
    simp [hδ_eq, hχ0]
  have hd_ae : ∀ q : Fin 2 × Fin H.dim,
      (fun y => H.target d q.1 i q.2 y) =ᵐ[volume.restrict (H.core i)]
        fun y => g i q.1 q.2 y - H.target (ζ m) q.1 i q.2 y := fun q =>
    (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy => by
      simp only [Cover.target, Cover.components, d, map_sub, Pi.sub_apply]
      rw [← target_reconstructSection H i (g i) hy q.1 q.2]; rfl)
  have hd_sob : IsChartSobolevVec (H.core i) (k - 1) p'
      (fun y (q : Fin 2 × Fin H.dim) => H.target d q.1 i q.2 y) := fun q =>
    (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _ (hd_ae q).symm
      (isChartSobolev_sub (H.isOpen i) hp (x (q.1, i, q.2)).property ((hζ m).2 q.1 i q.2))).1
  obtain ⟨hap_sob, hap_le⟩ := hAP_mul (fun y q => H.target d q.1 i q.2 y) hd_sob
  have hδ_sob_i : ∀ l j, IsChartSobolev (H.core i) (k - 1) p' (H.target δ l i j) ∧
      chartSobolevNorm (H.core i) (k - 1) p' (H.target δ l i j) ≤
        Cχ * chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj d) l i j) := fun l j => by
    have hap_eq : (fun y => (antiProjMatrix H i y).mulVec (fun r => H.target d r.1 i r.2 y) (l, j)) =ᵐ[volume.restrict (H.core i)]
        H.target (antiProj d) l i j :=
      (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy =>
        (target_antiProj_eq_mulVec H i hd_lin hy l j).symm)
    have h1 := (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _ hap_eq (hap_sob (l, j))).1
    obtain ⟨h2s, h2n⟩ := hχ_mul (fun y (_ : Unit) => H.target (antiProj d) l i j y) (fun _ => h1)
    have hmul_eq : (fun y => Matrix.mulVec (fun (_ _ : Unit) => χ i ((H.coord i).symm y))
        (fun _ => H.target (antiProj d) l i j y) ()) = H.target δ l i j := funext fun y => by
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, hδ_eq,
        Cover.target, Cover.components, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    refine ⟨hmul_eq ▸ h2s (), ?_⟩
    have h3 : chartSobolevNorm (H.core i) (k - 1) p' (H.target δ l i j) =
        chartSobolevNormVec (H.core i) (k - 1) p'
          (fun y => Matrix.mulVec (fun (_ _ : Unit) => χ i ((H.coord i).symm y))
            (fun _ => H.target (antiProj d) l i j y)) := by
      simp [chartSobolevNormVec, hmul_eq]
    rw [h3]; simpa [chartSobolevNormVec] using h2n
  have hnorm_i : ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target δ l i j) ≤
      Cχ * Cap * (2 * H.dim + 1) * ‖x - u m‖ := by
    have hsum_ap : ∑ l : Fin 2, ∑ j : Fin H.dim,
        chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj d) l i j) ≤
        Cap * ((2 * H.dim : ℝ) * ‖x - u m‖) := by
      rw [← Fintype.sum_prod_type (f := fun q : Fin 2 × Fin H.dim =>
        chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj d) q.1 i q.2))]
      have heq1 : ∑ q : Fin 2 × Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj d) q.1 i q.2) =
          chartSobolevNormVec (H.core i) (k - 1) p' (fun y => (antiProjMatrix H i y).mulVec (fun r => H.target d r.1 i r.2 y)) :=
        Finset.sum_congr rfl fun q _ => (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _
          ((ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun y hy =>
            (target_antiProj_eq_mulVec H i hd_lin hy q.1 q.2).symm)) (hap_sob q)).2.2.symm
      rw [heq1]
      refine hap_le.trans (mul_le_mul_of_nonneg_left ?_ hCap_pos.le)
      calc chartSobolevNormVec (H.core i) (k - 1) p' (fun y q => H.target d q.1 i q.2 y)
          ≤ ∑ _q : Fin 2 × Fin H.dim, ‖x - u m‖ := Finset.sum_le_sum fun q _ => by
            have hq : chartSobolevNorm (H.core i) (k - 1) p' (H.target d q.1 i q.2) =
                (letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen i) hp; ‖x (q.1, i, q.2) - u m (q.1, i, q.2)‖) := by
              letI := chartWNormedAddCommGroup (k := k - 1) (H.isOpen i) hp
              have hdiff_ae : H.target d q.1 i q.2 =ᵐ[volume.restrict (H.core i)]
                  ((x (q.1, i, q.2) - u m (q.1, i, q.2)).val : PlaneCoord → ℝ) := by
                refine (hd_ae q).trans ?_
                rw [← hu_eq m]
                filter_upwards [AEEqFun.coeFn_sub (x (q.1, i, q.2)).val (toChartW ((hζ m).2 q.1 i q.2)).val,
                  AEEqFun.coeFn_mk (H.target (ζ m) q.1 i q.2) (aestronglyMeasurable_of_isChartSobolev ((hζ m).2 q.1 i q.2))] with y h1 h2
                change g i q.1 q.2 y - H.target (ζ m) q.1 i q.2 y =
                  ((x (q.1, i, q.2)).val - (toChartW ((hζ m).2 q.1 i q.2)).val) y
                rw [h1, Pi.sub_apply, toChartW, h2]
              exact (chartCalculus.1 (H.core i) (H.isOpen i) (k - 1) p' hp _ _ hdiff_ae (hd_sob q)).2.2
            rw [hq]
            exact formAmbient_coord_norm_le H k hp (x - u m) (q.1, i, q.2)
        _ = (2 * H.dim : ℝ) * ‖x - u m‖ := by simp [Finset.sum_const, nsmul_eq_mul]
    calc ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target δ l i j)
        ≤ ∑ l : Fin 2, ∑ j : Fin H.dim, Cχ * chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj d) l i j) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => (hδ_sob_i l j).2
      _ = Cχ * ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target (antiProj d) l i j) := by
          simp only [← Finset.mul_sum]
      _ ≤ Cχ * (Cap * ((2 * H.dim : ℝ) * ‖x - u m‖)) := mul_le_mul_of_nonneg_left hsum_ap hCχ_pos.le
      _ ≤ Cχ * Cap * (2 * H.dim + 1) * ‖x - u m‖ := by
          have h1 : (2 * H.dim : ℝ) * ‖x - u m‖ ≤ (2 * H.dim + 1 : ℝ) * ‖x - u m‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCap_pos.le) hCχ_pos.le
          linarith
  refine ⟨fun l' i' j' => (hCtr i' δ hδ_lin hδ_supp (fun l j => (hδ_sob_i l j).1) l' j').1, fun l' i' j' => ?_⟩
  have h1 := (hCtr i' δ hδ_lin hδ_supp (fun l j => (hδ_sob_i l j).1) l' j').2
  have hCtr_le : Ctr i' ≤ Cmax := by
    have hsingle : Ctr i' ≤ ∑ i'' : Fin H.count, Ctr i'' :=
      Finset.single_le_sum (f := Ctr) (fun i'' _ => (hCtr_pos i'').le) (Finset.mem_univ i')
    change Ctr i' ≤ ∑ i'' : Fin H.count, Ctr i'' + 1
    linarith
  have h2 : Ctr i' * (Cχ * Cap * (2 * H.dim + 1) * ‖x - u m‖) ≤
      Cmax * (Cχ * Cap * (2 * H.dim + 1) * ‖x - u m‖) :=
    mul_le_mul_of_nonneg_right hCtr_le (by positivity)
  calc chartSobolevNorm (H.core i') (k - 1) p' (H.target δ l' i' j')
      ≤ Ctr i' * ∑ l : Fin 2, ∑ j : Fin H.dim, chartSobolevNorm (H.core i) (k - 1) p' (H.target δ l i j) := h1
    _ ≤ Ctr i' * (Cχ * Cap * (2 * H.dim + 1) * ‖x - u m‖) := mul_le_mul_of_nonneg_left hnorm_i (hCtr_pos i').le
    _ ≤ Cmax * (Cχ * Cap * (2 * H.dim + 1) * ‖x - u m‖) := h2
    _ = Cmax * Cχ * Cap * (2 * H.dim + 1) * ‖x - u m‖ := by ring

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
