import ImplicitAtlas.Impl.Full.GW.CokernelComparison.CokernelTransfer
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.RealizeSource
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.RealizeTarget
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle.Points
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

/-!
# Identification of `SourceBanach`/`FormBanach` with `Model a 6 2` and the nodal Fredholm operator

1. Identifies `SourceBanach M₆.H 6 2` with `M₆.U` and `M₆.Y` with `FormBanach M₆.H 6 2`.
2. For any nodal curve `a.domain.curve`, identifies `M₆.U` with the closed finite-codimensional
   nodal subspace `L ⊆ W` of the pullback bundle `B`, and pulls back `restrictedOperator D_B L`
   to a Fredholm operator `D_M : M₆.U →L[ℝ] M₆.Y` satisfying `(B.localOperator b).WeakEquation`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Isometric equivalence between `SourceBanach M₆.H 6 2` and `M₆.U`. -/
def modelSourceEquiv (M₆ : Model a 6 2) :
    SourceBanach M₆.H 6 2 admissible_six_two ≃L[ℝ] M₆.U :=
  letI := M₆.un; letI := M₆.us
  have hξ_inj : Function.Injective M₆.ξ := fun u₁ u₂ h => by
    have h0 : M₆.ξ (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
    have hnorm : ‖u₁ - u₂‖ = 0 := by
      rw [M₆.snorm, h0]
      unfold Cover.norm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have heq : M₆.H.source 0 i j = fun _ => 0 := funext fun y => components_zero M₆.H i j y
      rw [heq]; exact chartNorm_zero (M₆.H.core i) (M₆.H.isOpen i) 6 (ENNReal.ofReal 2)
        (admissible_isSobolevExponent admissible_six_two)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  let pre : SourceBanach M₆.H 6 2 admissible_six_two → M₆.U := fun v =>
    ((M₆.source (sourceBanachVal M₆.H 6 2 admissible_six_two v)).2
      (sourceBanachVal_mem M₆.H 6 2 admissible_six_two v)).choose
  have hpre : ∀ v, M₆.ξ (pre v) = sourceBanachVal M₆.H 6 2 admissible_six_two v := fun v =>
    ((M₆.source (sourceBanachVal M₆.H 6 2 admissible_six_two v)).2
      (sourceBanachVal_mem M₆.H 6 2 admissible_six_two v)).choose_spec
  let fwd : SourceBanach M₆.H 6 2 admissible_six_two →L[ℝ] M₆.U :=
    LinearMap.mkContinuous
      { toFun := pre
        map_add' := fun u v => hξ_inj (by rw [map_add, hpre, hpre, hpre, map_add])
        map_smul' := fun r v => hξ_inj (by rw [RingHom.id_apply, _root_.map_smul, hpre, hpre, _root_.map_smul]) }
      1 (fun v => by
        change ‖pre v‖ ≤ 1 * ‖v‖
        rw [one_mul, norm_sourceBanach, M₆.snorm, hpre]; rfl)
  let bwd : M₆.U →L[ℝ] SourceBanach M₆.H 6 2 admissible_six_two :=
    LinearMap.mkContinuous
      { toFun := fun u => sourceBanachMk M₆.H 6 2 admissible_six_two (M₆.ξ u)
          ((M₆.source (M₆.ξ u)).1 ⟨u, rfl⟩)
        map_add' := fun u v => sourceBanach_ext (by
          change M₆.ξ (u + v) = sourceBanachVal M₆.H 6 2 admissible_six_two
            (sourceBanachMk M₆.H 6 2 admissible_six_two (M₆.ξ u) _ +
             sourceBanachMk M₆.H 6 2 admissible_six_two (M₆.ξ v) _)
          rw [map_add, map_add]; rfl)
        map_smul' := fun r u => sourceBanach_ext (by
          change M₆.ξ (r • u) = sourceBanachVal M₆.H 6 2 admissible_six_two
            (r • sourceBanachMk M₆.H 6 2 admissible_six_two (M₆.ξ u) _)
          rw [_root_.map_smul, _root_.map_smul]; rfl) }
      1 (fun u => by
        rw [one_mul, norm_sourceBanach, M₆.snorm]; rfl)
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun v => sourceBanach_ext (by change M₆.ξ (pre v) = _; exact hpre v))
    (fun u => hξ_inj (hpre _))

theorem modelSourceEquiv_symm_val (M₆ : Model a 6 2) (u : M₆.U) :
    sourceBanachVal M₆.H 6 2 admissible_six_two ((modelSourceEquiv M₆).symm u) = M₆.ξ u := rfl

/-- Continuous linear equivalence between `M₆.Y` and `FormBanach M₆.H 6 2`. -/
def modelTargetEquiv (M₆ : Model a 6 2) :
    M₆.Y ≃L[ℝ] FormBanach M₆.H 6 2 (admissible_isSobolevExponent admissible_six_two) :=
  letI := M₆.yn; letI := M₆.ys; letI := M₆.yc
  let hp := admissible_isSobolevExponent admissible_six_two
  have hY_sob : ∀ y : M₆.Y, SobolevForm M₆.H 6 2 (M₆.η y) := fun y =>
    let h := (M₆.target (M₆.η y)).1 ⟨y, rfl⟩
    ⟨h.1, fun l i j => (h.2 l i j).1⟩
  let T : M₆.Y →L[ℝ] FormBanach M₆.H 6 2 hp :=
    LinearMap.mkContinuous
      { toFun := fun y => toFormBanach M₆.H 6 hp (M₆.η y) (hY_sob y)
        map_add' := fun y₁ y₂ => by
          have h := toFormBanach_add M₆.H 6 hp (hY_sob y₁) (hY_sob y₂) (map_add M₆.η y₁ y₂ ▸ hY_sob (y₁ + y₂))
          dsimp only; rw [← h]; congr 1; exact map_add M₆.η y₁ y₂
        map_smul' := fun r y => by
          have h := toFormBanach_smul M₆.H 6 hp r (hY_sob y) (_root_.map_smul M₆.η r y ▸ hY_sob (r • y))
          dsimp only [RingHom.id_apply]; rw [← h]; congr 1; exact _root_.map_smul M₆.η r y }
      1 (fun y => by
        rw [one_mul, M₆.tnorm]
        exact norm_toFormBanach_le M₆.H 6 hp (M₆.η y) (hY_sob y))
  have hlow : ∀ y : M₆.Y, ‖y‖ ≤ (2 * M₆.H.count * M₆.H.dim : ℝ) * ‖T y‖ := fun y => by
    rw [M₆.tnorm]; exact formNorm_le_norm_toFormBanach M₆.H 6 hp (M₆.η y) (hY_sob y)
  have hT_inj : Function.Injective T := fun y₁ y₂ h => by
    have h0 : ‖y₁ - y₂‖ ≤ 0 := by
      have := hlow (y₁ - y₂); rw [map_sub, h, sub_self, norm_zero, mul_zero] at this; exact this
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))
  have hT_closed : IsClosed (Set.range T) := by
    refine IsSeqClosed.isClosed fun u z hu hz => ?_
    choose y hy using hu
    have hcauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hcT : CauchySeq (fun m => T (y m)) := by
        simpa [hy] using hz.cauchySeq
      set K : ℝ := (2 * M₆.H.count * M₆.H.dim : ℝ) + 1
      have hK : 0 < K := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcT (ε / K) (div_pos hε hK)
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      have h1 := hlow (y i - y j)
      rw [map_sub] at h1
      have h2 : ‖T (y i) - T (y j)‖ < ε / K := by simpa [dist_eq_norm] using hN i hi j hj
      calc ‖y i - y j‖ ≤ (2 * M₆.H.count * M₆.H.dim : ℝ) * ‖T (y i) - T (y j)‖ := h1
        _ ≤ K * ‖T (y i) - T (y j)‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
        _ < K * (ε / K) := mul_lt_mul_of_pos_left h2 hK
        _ = ε := mul_div_cancel₀ ε hK.ne'
    obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨y₀, tendsto_nhds_unique ((T.continuous.tendsto y₀).comp hy₀) (hz.congr fun m => (hy m).symm)⟩
  have hT_surj : Function.Surjective T := by
    have hsub : {z : FormBanach M₆.H 6 2 hp | ∃ (η : NormalizedSections J a.domain a.u) (hη : SmoothForm a η),
        z = toFormBanach M₆.H 6 hp η (smoothForm_sobolev hη M₆.H 6 (by norm_num))} ⊆ Set.range T := by
      rintro z ⟨η, hη, rfl⟩
      have hmem : Vertical.Form a η ∧ ∀ l, M₆.H.sobolev 5 2 (M₆.H.target η l) :=
        ⟨hη.1, fun l i j => ⟨(smoothForm_sobolev hη M₆.H 6 (by norm_num)).2 l i j,
          ((smoothForm_contDiffOn hη M₆.H l i j).mono
            (subset_closure.trans (core_relCompact_chartDomain M₆.H i).2)).continuousOn⟩⟩
      obtain ⟨y, hy⟩ := (M₆.target η).2 hmem
      refine ⟨y, ?_⟩
      change toFormBanach M₆.H 6 hp (M₆.η y) (hY_sob y) = _
      congr 1
    have huniv : Set.range T = Set.univ := by
      rw [← hT_closed.closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hsub) (smooth_dense_formBanach M₆.H 6 (by norm_num)).closure_eq
    exact Set.range_eq_univ.1 huniv
  ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hT_inj) (LinearMap.range_eq_top.2 hT_surj)

theorem modelTargetEquiv_apply (M₆ : Model a 6 2) (y : M₆.Y) (hsob : SobolevForm M₆.H 6 2 (M₆.η y)) :
    modelTargetEquiv M₆ y = toFormBanach M₆.H 6 (admissible_isSobolevExponent admissible_six_two) (M₆.η y) hsob :=
  rfl

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
