import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidual
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Basic

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open Topology Filter AN EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Basic

private lemma le_of_sq_le_sq' {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma hasFDerivAt_of_quadratic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {ξ : E} {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hrem : ∀ h : E, ‖h‖ ≤ R → ‖f (ξ + h) - f ξ - L h‖ ≤ C * ‖h‖ ^ 2) :
    HasFDerivAt f L ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) (lt_min hR (div_pos hc hC))] with h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  have hhR : ‖h‖ ≤ R := le_trans hh (min_le_left _ _)
  have hhc : ‖h‖ ≤ c / C := le_trans hh (min_le_right _ _)
  calc ‖f (ξ + h) - f ξ - L h‖
      ≤ C * ‖h‖ ^ 2 := hrem h hhR
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        have := mul_le_mul_of_nonneg_left hhc hC.le
        rwa [mul_div_cancel₀ _ hC.ne'] at this

theorem proved : UniformDifferentialBound := by
  intro I g w σ hg hw _hσ
  have hPts : MovingPoints I g w :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic.proved
      I g w hg hw
  obtain ⟨R₁, hR₁, hPw_ev⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.Basic.proved
      I g w hg hw hPts
  obtain ⟨R₂, C₂, hR₂, hC₂, hCore_ev⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Basic.proved
      I g w hg hw hPts
  obtain ⟨R₃, C₃, hR₃, hC₃, hNeck_ev⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Basic.proved
      I g w hg hw
  obtain ⟨_, _, _, _, _, hev_w⟩ := hw
  set R : ℝ := R₁ ⊓ (R₂ ⊓ R₃)
  have hR : 0 < R := lt_min hR₁ (lt_min hR₂ hR₃)
  set C : ℝ := Real.sqrt (C₂ + C₃)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (add_pos hC₂ hC₃)
  have hC_sq : C ^ 2 = C₂ + C₃ := Real.sq_sqrt (add_pos hC₂ hC₃).le
  refine ⟨R, C, hR, hC_pos, ?_⟩
  filter_upwards [hev_w, hPw_ev, hCore_ev, hNeck_ev] with p hp_w hp_pw hp_core hp_neck
  change ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R →
    ξ ∈ w.dom p ∧ DifferentiableAt ℝ (w.f p).F ξ ∧
      ‖fderiv ℝ (w.f p).F ξ - (w.f p).D‖ ≤ C * ‖ξ‖
  obtain ⟨_, hform_range, _, hform_norm, _, hform_inj⟩ := hp_w.1
  intro ξ hξR
  have hξ1 : ‖ξ‖ ≤ R₁ := le_trans hξR (min_le_left _ _)
  have hξ2 : ‖ξ‖ ≤ R₂ := le_trans hξR (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ3 : ‖ξ‖ ≤ R₃ := le_trans hξR (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hdom, hadd, hsmul, halg⟩ := hp_pw ξ hξ1
  obtain ⟨hcore_ex, hcore_lip, hcore_rem⟩ := hp_core ξ hξ2
  obtain ⟨hneck_ex, hneck_lip, hneck_rem⟩ := hp_neck ξ hξ3
  have hex_lift : ∀ ζ : (w.f p).X, ∃ η : (w.f p).H, w.form p η = diffForm w p ξ ζ := by
    intro ζ
    obtain ⟨a, ha⟩ := hcore_ex ζ
    obtain ⟨b, hb⟩ := hneck_ex ζ
    have hT : g.TargetSq p (diffForm w p ξ ζ) ((∑ i, a i) + ∑ j, b j) :=
      ⟨halg ζ, a, b, ha, hb, rfl⟩
    exact (hform_range _).mpr ⟨_, hT⟩
  obtain ⟨Lfun, hLfun⟩ := Classical.axiomOfChoice hex_lift
  obtain ⟨Llin, hLlin_apply⟩ :
      ∃ Llin : (w.f p).X →ₗ[ℝ] (w.f p).H, ∀ ζ, Llin ζ = Lfun ζ :=
    ⟨{ toFun := Lfun
       map_add' := fun ζ₁ ζ₂ => hform_inj <| by
         rw [map_add, hLfun, hLfun, hLfun]
         funext z v
         exact hadd ζ₁ ζ₂ z v
       map_smul' := fun c ζ => hform_inj <| by
         rw [map_smul, hLfun, hLfun]
         funext z v
         exact hsmul c ζ z v }, fun _ => rfl⟩
  have hLlin : ∀ ζ, w.form p (Llin ζ) = diffForm w p ξ ζ := fun ζ => by
    rw [hLlin_apply, hLfun]
  have hlip : ∀ ζ : (w.f p).X, ‖Llin ζ - (w.f p).D ζ‖ ≤ C * ‖ξ‖ * ‖ζ‖ := by
    intro ζ
    obtain ⟨a, ha, ha_sum⟩ := hcore_lip ζ
    obtain ⟨b, hb, hb_sum⟩ := hneck_lip ζ
    have hT := hform_norm (Llin ζ - (w.f p).D ζ)
    obtain ⟨_, a', b', ha', hb', hnorm_sq⟩ := hT
    have heq_form : w.form p (Llin ζ - (w.f p).D ζ) =
        fun z v => diffForm w p ξ ζ z v - w.form p ((w.f p).D ζ) z v := by
      rw [map_sub, hLlin]; rfl
    have ha_eq : ∀ i, a' i = a i := fun i => by
      have h1 := ha' i
      rw [heq_form] at h1
      exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.CompactSq.unique h1 (ha i)
    have hb_eq : ∀ j, b' j = b j := fun j => by
      have h1 := hb' j
      rw [heq_form] at h1
      exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.CylSq.unique h1 (hb j)
    have hsq : ‖Llin ζ - (w.f p).D ζ‖ ^ 2 ≤ (C * ‖ξ‖ * ‖ζ‖) ^ 2 := by
      rw [hnorm_sq]
      simp_rw [ha_eq, hb_eq]
      calc (∑ i, a i) + ∑ j, b j
          ≤ C₂ * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 + C₃ * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := add_le_add ha_sum hb_sum
        _ = (C₂ + C₃) * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := by ring
        _ = C ^ 2 * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := by rw [hC_sq]
        _ = (C * ‖ξ‖ * ‖ζ‖) ^ 2 := by ring
    have hpos : 0 ≤ C * ‖ξ‖ * ‖ζ‖ := mul_nonneg (mul_nonneg hC_pos.le (norm_nonneg ξ)) (norm_nonneg ζ)
    exact le_of_sq_le_sq' (norm_nonneg _) hpos hsq
  obtain ⟨L, hL_apply⟩ :
      ∃ L : (w.f p).X →L[ℝ] (w.f p).H, ∀ ζ, L ζ = Llin ζ :=
    ⟨Llin.mkContinuous (C * ‖ξ‖ + ‖(w.f p).D‖) fun ζ => by
      calc ‖Llin ζ‖
          = ‖(Llin ζ - (w.f p).D ζ) + (w.f p).D ζ‖ := by rw [sub_add_cancel]
        _ ≤ ‖Llin ζ - (w.f p).D ζ‖ + ‖(w.f p).D ζ‖ := norm_add_le _ _
        _ ≤ C * ‖ξ‖ * ‖ζ‖ + ‖(w.f p).D‖ * ‖ζ‖ := add_le_add (hlip ζ) ((w.f p).D.le_opNorm ζ)
        _ = (C * ‖ξ‖ + ‖(w.f p).D‖) * ‖ζ‖ := by ring, fun _ => rfl⟩
  have hL_lip : ‖L - (w.f p).D‖ ≤ C * ‖ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pos.le (norm_nonneg ξ)) fun ζ => ?_
    rw [ContinuousLinearMap.sub_apply, hL_apply]
    exact hlip ζ
  have hrem : ∀ h : (w.f p).X, ‖h‖ ≤ R → ‖(w.f p).F (ξ + h) - (w.f p).F ξ - L h‖ ≤ C * ‖h‖ ^ 2 := by
    intro h hhR
    have hh2 : ‖h‖ ≤ R₂ := le_trans hhR (le_trans (min_le_right _ _) (min_le_left _ _))
    have hh3 : ‖h‖ ≤ R₃ := le_trans hhR (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨a, ha, ha_sum⟩ := hcore_rem h hh2
    obtain ⟨b, hb, hb_sum⟩ := hneck_rem h hh3
    have hT := hform_norm ((w.f p).F (ξ + h) - (w.f p).F ξ - L h)
    obtain ⟨_, a', b', ha', hb', hnorm_sq⟩ := hT
    have heq_form : w.form p ((w.f p).F (ξ + h) - (w.f p).F ξ - L h) =
        fun z v => w.form p ((w.f p).F (ξ + h)) z v - w.form p ((w.f p).F ξ) z v - diffForm w p ξ h z v := by
      rw [map_sub, map_sub, hL_apply, hLlin]; rfl
    have ha_eq : ∀ i, a' i = a i := fun i => by
      have h1 := ha' i
      rw [heq_form] at h1
      exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.CompactSq.unique h1 (ha i)
    have hb_eq : ∀ j, b' j = b j := fun j => by
      have h1 := hb' j
      rw [heq_form] at h1
      exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.CylSq.unique h1 (hb j)
    have hsq : ‖(w.f p).F (ξ + h) - (w.f p).F ξ - L h‖ ^ 2 ≤ (C * ‖h‖ ^ 2) ^ 2 := by
      rw [hnorm_sq]
      simp_rw [ha_eq, hb_eq]
      calc (∑ i, a i) + ∑ j, b j
          ≤ C₂ * ‖h‖ ^ 4 + C₃ * ‖h‖ ^ 4 := add_le_add ha_sum hb_sum
        _ = (C₂ + C₃) * ‖h‖ ^ 4 := by ring
        _ = C ^ 2 * ‖h‖ ^ 4 := by rw [hC_sq]
        _ = (C * ‖h‖ ^ 2) ^ 2 := by ring
    have hpos : 0 ≤ C * ‖h‖ ^ 2 := mul_nonneg hC_pos.le (sq_nonneg ‖h‖)
    exact le_of_sq_le_sq' (norm_nonneg _) hpos hsq
  have hFderiv : HasFDerivAt (w.f p).F L ξ := hasFDerivAt_of_quadratic hR hC_pos hrem
  refine ⟨hdom, hFderiv.differentiableAt, ?_⟩
  rw [hFderiv.fderiv]
  exact hL_lip

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Basic
