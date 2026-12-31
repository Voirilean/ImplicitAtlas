import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Det

/-!
# Positive-determinant chart transitions preserve `chartEquiv`

If two charts `e₁, e₂ : PartialHomeomorph Y (VFC.Rn m)` contain `y` in their sources and
`v ↦ e₂ (e₁.symm v)` has Fréchet derivative `D` at `e₁ y` with `0 < LinearMap.det D.toLinearMap`,
then `chartEquiv e₂ y hy₂ = chartEquiv e₁ y hy₁`.
-/

noncomputable section

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Transition

unseal SA.vectorOrientation in
/-- A linear automorphism of `ℝ^m` with positive determinant acts as the identity on
`HA.pointH ℤ (0 : VFC.Rn m) m`. -/
lemma pointMap_linear_pos_det {m : ℕ} (L : VFC.Rn m ≃L[ℝ] VFC.Rn m)
    (hdet : 0 < LinearMap.det (L : VFC.Rn m →ₗ[ℝ] VFC.Rn m))
    (a : HA.pointH ℤ (0 : VFC.Rn m) m) :
    HA.pointMap ℤ (0 : VFC.Rn m) (0 : VFC.Rn m) m ⟨L, L.continuous⟩ (linear_punctured L) a = a := by
  have hact := orientationMap_det ℤ m L a
  have hrel := relCast_orientationMap ℤ m L (linear_punctured L) a
  change HA.pointMap ℤ (0 : VFC.Rn m) (0 : VFC.Rn m) m ⟨L, L.continuous⟩ (linear_punctured L) a =
    (orientationMap ℤ m L).hom a at hrel
  rw [hrel, hact, sgn, if_pos hdet, one_smul]

/-- Helper: how `chartEquiv e y hy` evaluates on a map `ψ : C(U, Y)` landing inside `e.source`. -/
lemma chartEquiv_comp_pointMap {Y U : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace U]
    {m : ℕ} (e : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy : y ∈ e.source)
    (u₀ : U) (ψ : C(U, Y)) (_hψu : ψ u₀ = y) (hψsrc : ∀ u, ψ u ∈ e.source)
    (hψm : Set.MapsTo ψ ({u₀}ᶜ : Set U) ({y}ᶜ : Set Y))
    (hcomp : Set.MapsTo (⟨fun u => e (ψ u) - e y,
      (e.continuousOn.comp_continuous ψ.continuous hψsrc).sub continuous_const⟩ : C(U, VFC.Rn m))
      ({u₀}ᶜ : Set U) ({(0 : VFC.Rn m)}ᶜ))
    (a : HA.pointH ℤ u₀ m) :
    chartEquiv e y hy (HA.pointMap ℤ u₀ y m ψ hψm a) =
      HA.pointMap ℤ u₀ (0 : VFC.Rn m) m
        ⟨fun u => e (ψ u) - e y,
          (e.continuousOn.comp_continuous ψ.continuous hψsrc).sub continuous_const⟩
        hcomp a := by
  let ψs : C(U, e.source) := ⟨fun u => ⟨ψ u, hψsrc u⟩, ψ.continuous.subtype_mk hψsrc⟩
  let iS : C(e.source, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let iT : C(e.target, VFC.Rn m) := ⟨Subtype.val, continuous_subtype_val⟩
  let eST : C(e.source, e.target) := ⟨e.toHomeomorphSourceTarget, e.toHomeomorphSourceTarget.continuous⟩
  have hψs_m : Set.MapsTo ψs ({u₀}ᶜ : Set U) ({(⟨y, hy⟩ : e.source)}ᶜ) :=
    fun u hu h => hψm hu (congrArg Subtype.val h)
  have hiS_m : Set.MapsTo iS ({(⟨y, hy⟩ : e.source)}ᶜ) ({y}ᶜ : Set Y) :=
    fun _ h he => h (Subtype.ext he)
  have heST_m : Set.MapsTo eST ({(⟨y, hy⟩ : e.source)}ᶜ) ({(⟨e y, e.map_source hy⟩ : e.target)}ᶜ) :=
    fun _ h he => h (e.toHomeomorphSourceTarget.injective he)
  have hiT_m : Set.MapsTo iT ({(⟨e y, e.map_source hy⟩ : e.target)}ᶜ) ({e y}ᶜ : Set (VFC.Rn m)) :=
    fun _ h he => h (Subtype.ext he)
  have h1 : HA.pointMap ℤ u₀ y m ψ hψm a =
      HA.pointInclusion ℤ e.source y hy m (HA.pointMap ℤ u₀ ⟨y, hy⟩ m ψs hψs_m a) := by
    unfold HA.pointInclusion
    change HA.pointMap ℤ u₀ y m ψ hψm a =
      HA.pointMap ℤ ⟨y, hy⟩ y m iS hiS_m (HA.pointMap ℤ u₀ ⟨y, hy⟩ m ψs hψs_m a)
    rw [← pointMap_comp ℤ u₀ ⟨y, hy⟩ y m ψs iS hψs_m hiS_m]
    exact pointMap_congr ℤ u₀ y m ψ (iS.comp ψs) (fun _ => rfl) hψm (hiS_m.comp hψs_m) a
  rw [h1]
  unfold chartEquiv chartEquivR
  rw [LinearEquiv.trans_apply, transEquiv_apply]
  change HA.pointMap ℤ (e y) 0 m (subMap (e y)) (subMap_mapsTo (e y))
    (HA.pointTransport ℤ (HA.Impl.LocalExcision.pointExcision ℤ) e y hy m
      (HA.pointInclusion ℤ e.source y hy m (HA.pointMap ℤ u₀ ⟨y, hy⟩ m ψs hψs_m a))) = _
  unfold HA.pointTransport
  simp only [LinearEquiv.trans_apply]
  have hcancel : (LinearEquiv.ofBijective _
      (HA.Impl.LocalExcision.pointExcision ℤ Y e.source e.open_source y hy m)).symm
      (HA.pointInclusion ℤ e.source y hy m (HA.pointMap ℤ u₀ ⟨y, hy⟩ m ψs hψs_m a)) =
      HA.pointMap ℤ u₀ ⟨y, hy⟩ m ψs hψs_m a :=
    LinearEquiv.symm_apply_apply _ _
  rw [hcancel]
  change HA.pointMap ℤ (e y) 0 m (subMap (e y)) (subMap_mapsTo (e y))
    (HA.pointMap ℤ ⟨e y, e.map_source hy⟩ (e y) m iT hiT_m
      (HA.pointMap ℤ ⟨y, hy⟩ ⟨e y, e.map_source hy⟩ m eST heST_m
        (HA.pointMap ℤ u₀ ⟨y, hy⟩ m ψs hψs_m a))) = _
  have h1m : Set.MapsTo (eST.comp ψs) ({u₀}ᶜ) ({(⟨e y, e.map_source hy⟩ : e.target)}ᶜ) :=
    heST_m.comp hψs_m
  have h2m : Set.MapsTo (iT.comp (eST.comp ψs)) ({u₀}ᶜ) ({e y}ᶜ : Set (VFC.Rn m)) :=
    hiT_m.comp h1m
  rw [← pointMap_comp ℤ u₀ ⟨y, hy⟩ ⟨e y, e.map_source hy⟩ m ψs eST hψs_m heST_m,
      ← pointMap_comp ℤ u₀ ⟨e y, e.map_source hy⟩ (e y) m (eST.comp ψs) iT h1m hiT_m,
      ← pointMap_comp ℤ u₀ (e y) 0 m (iT.comp (eST.comp ψs)) (subMap (e y))
        h2m (subMap_mapsTo (e y))]
  exact pointMap_congr ℤ u₀ 0 m _ _ (fun _ => rfl) _ hcomp a

/-- Analytic neighborhood and linear approximation for a positive-determinant chart transition. -/
private lemma exists_pos_det_ball {Y : Type} [TopologicalSpace Y] {m : ℕ}
    (e₁ e₂ : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (D : VFC.Rn m →L[ℝ] VFC.Rn m)
    (hD : HasFDerivAt (fun v => e₂ (e₁.symm v)) D (e₁ y))
    (hdet : 0 < LinearMap.det D.toLinearMap) :
    ∃ (L : VFC.Rn m ≃L[ℝ] VFC.Rn m) (r c : ℝ),
      0 < r ∧ 0 < c ∧ 0 < LinearMap.det L.toLinearMap ∧
      (∀ w : VFC.Rn m, c * ‖w‖ ≤ ‖L w‖) ∧
      (∀ w ∈ Metric.ball (0 : VFC.Rn m) r,
        w + e₁ y ∈ e₁.target ∧ e₁.symm (w + e₁ y) ∈ e₂.source ∧
        ‖e₂ (e₁.symm (w + e₁ y)) - e₂ y - L w‖ ≤ (c / 2) * ‖w‖) := by
  let L : VFC.Rn m ≃L[ℝ] VFC.Rn m :=
    (D.toLinearMap.equivOfDetNeZero hdet.ne').toContinuousLinearEquiv
  have hL_toLinearMap : L.toLinearMap = D.toLinearMap := by ext w; rfl
  have hL_det : 0 < LinearMap.det L.toLinearMap := by rw [hL_toLinearMap]; exact hdet
  have hpos : (0 : ℝ) < ‖(L.symm : VFC.Rn m →L[ℝ] VFC.Rn m)‖ + 1 :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let c : ℝ := (‖(L.symm : VFC.Rn m →L[ℝ] VFC.Rn m)‖ + 1)⁻¹
  have hc : 0 < c := inv_pos.mpr hpos
  have hL_lb : ∀ w : VFC.Rn m, c * ‖w‖ ≤ ‖L w‖ := fun w => by
    have h1 : ‖w‖ ≤ ‖(L.symm : VFC.Rn m →L[ℝ] VFC.Rn m)‖ * ‖L w‖ := by
      have h := (L.symm : VFC.Rn m →L[ℝ] VFC.Rn m).le_opNorm (L w)
      rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h
      exact h
    have h2 : ‖w‖ ≤ (‖(L.symm : VFC.Rn m →L[ℝ] VFC.Rn m)‖ + 1) * ‖L w‖ := by
      nlinarith [norm_nonneg (L w)]
    calc c * ‖w‖ = ‖w‖ / (‖(L.symm : VFC.Rn m →L[ℝ] VFC.Rn m)‖ + 1) := by
          rw [div_eq_inv_mul]
      _ ≤ ‖L w‖ := (div_le_iff₀ hpos).mpr (by linarith)
  let W : Set (VFC.Rn m) :=
    (addMap (e₁ y)) ⁻¹' (e₁.target ∩ e₁.symm ⁻¹' e₂.source)
  have hW_open : IsOpen W :=
    (e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source).preimage
      (addMap (e₁ y)).continuous
  have h0W : (0 : VFC.Rn m) ∈ W := by
    refine ⟨by simpa [addMap] using e₁.map_source hy₁, ?_⟩
    show e₁.symm (0 + e₁ y) ∈ e₂.source
    rw [zero_add, e₁.left_inv hy₁]
    exact hy₂
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  have hsmall : ∀ᶠ x in nhds (e₁ y),
      ‖e₂ (e₁.symm x) - e₂ (e₁.symm (e₁ y)) - D (x - e₁ y)‖ ≤ (c / 2) * ‖x - e₁ y‖ :=
    hD.isLittleO.bound (half_pos hc)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨L, min r₁ r₂, c, lt_min hr₁ hr₂, hc, hL_det, hL_lb, fun w hw => ?_⟩
  have hw1 : w ∈ W := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hw)
  refine ⟨hw1.1, hw1.2, ?_⟩
  have hw2 : dist (w + e₁ y) (e₁ y) < r₂ := by
    rw [dist_eq_norm, add_sub_cancel_right]
    have hwr : ‖w‖ < min r₁ r₂ := by rwa [Metric.mem_ball, dist_zero_right] at hw
    exact lt_of_lt_of_le hwr (min_le_right _ _)
  have h := hball₂ hw2
  rw [e₁.left_inv hy₁, add_sub_cancel_right] at h
  exact h

/-- Straight-line homotopy on an abstract space `U` when `‖g u - f u‖ < ‖f u‖` away from `u₀`. -/
private lemma homotopy_linear_eq {U : Type} [TopologicalSpace U] {m : ℕ}
    (u₀ : U) (f g : C(U, VFC.Rn m))
    (hfm : Set.MapsTo f ({u₀}ᶜ) ({(0 : VFC.Rn m)}ᶜ))
    (hgm : Set.MapsTo g ({u₀}ᶜ) ({(0 : VFC.Rn m)}ᶜ))
    (hfg : ∀ u : U, u ≠ u₀ → ‖g u - f u‖ < ‖f u‖)
    (a : HA.pointH ℤ u₀ m) :
    HA.pointMap ℤ u₀ (0 : VFC.Rn m) m f hfm a =
      HA.pointMap ℤ u₀ (0 : VFC.Rn m) m g hgm a := by
  let H : C(U × unitInterval, VFC.Rn m) :=
    ⟨fun us => (1 - (us.2 : ℝ)) • f us.1 + (us.2 : ℝ) • g us.1,
     ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
       (f.continuous.comp continuous_fst)).add
       ((continuous_subtype_val.comp continuous_snd).smul (g.continuous.comp continuous_fst))⟩
  have hH : ∀ u : U, u ≠ u₀ → ∀ s : unitInterval, H (u, s) ≠ 0 := by
    intro u hu s hzero
    have hrewrite : H (u, s) = f u + (s : ℝ) • (g u - f u) := by
      change (1 - (s : ℝ)) • f u + (s : ℝ) • g u = _
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hrewrite] at hzero
    have heq : f u = -((s : ℝ) • (g u - f u)) := eq_neg_of_add_eq_zero_left hzero
    have hn := congrArg norm heq
    rw [norm_neg, norm_smul, Real.norm_of_nonneg s.2.1] at hn
    have hub : (s : ℝ) * ‖g u - f u‖ ≤ 1 * ‖g u - f u‖ :=
      mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _)
    linarith [hfg u hu]
  exact pointMap_homotopy ℤ u₀ (0 : VFC.Rn m) m f g hfm hgm H
    (fun u => by change f u = (1 - (0 : ℝ)) • f u + (0 : ℝ) • g u; simp)
    (fun u => by change g u = (1 - (1 : ℝ)) • f u + (1 : ℝ) • g u; simp)
    hH a

/-- Positive-determinant Fréchet differentiability of the chart transition `e₂ ∘ e₁⁻¹` at `e₁ y`
implies `chartEquiv e₂ y hy₂ b = chartEquiv e₁ y hy₁ b`. -/
theorem chartEquiv_eq_of_pos_det {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (e₁ e₂ : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (D : VFC.Rn m →L[ℝ] VFC.Rn m)
    (hD : HasFDerivAt (fun v => e₂ (e₁.symm v)) D (e₁ y))
    (hdet : 0 < LinearMap.det D.toLinearMap) (b : HA.pointH ℤ y m) :
    chartEquiv e₂ y hy₂ b = chartEquiv e₁ y hy₁ b := by
  obtain ⟨L, r, c, hr, hc, hL_det, hL_lb, hball⟩ :=
    exists_pos_det_ball e₁ e₂ y hy₁ hy₂ D hD hdet
  let V : Set (VFC.Rn m) := Metric.ball (0 : VFC.Rn m) r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have h0V : (0 : VFC.Rn m) ∈ V := Metric.mem_ball_self hr
  let v₀ : ↥V := ⟨0, h0V⟩
  have hVt : ∀ w : ↥V, w.1 + e₁ y ∈ e₁.target := fun w => (hball w.1 w.2).1
  have hVs₂ : ∀ w : ↥V, e₁.symm (w.1 + e₁ y) ∈ e₂.source := fun w => (hball w.1 w.2).2.1
  have hVs₁ : ∀ w : ↥V, e₁.symm (w.1 + e₁ y) ∈ e₁.source := fun w =>
    e₁.map_target (hVt w)
  have hVerr : ∀ w : ↥V, ‖e₂ (e₁.symm (w.1 + e₁ y)) - e₂ y - L w.1‖ ≤ (c / 2) * ‖w.1‖ :=
    fun w => (hball w.1 w.2).2.2
  let ψ : C(↥V, Y) :=
    ⟨fun w => e₁.symm (w.1 + e₁ y),
     e₁.continuousOn_symm.comp_continuous
       (continuous_subtype_val.add continuous_const) hVt⟩
  have hψ0 : ψ v₀ = y := by
    change e₁.symm (0 + e₁ y) = y
    rw [zero_add, e₁.left_inv hy₁]
  have hψm : Set.MapsTo ψ ({v₀}ᶜ) ({y}ᶜ : Set Y) := by
    intro w hw h
    apply hw
    apply Subtype.ext
    have h1 := congrArg e₁ h
    change e₁ (e₁.symm (w.1 + e₁ y)) = e₁ y at h1
    rw [e₁.right_inv (hVt w)] at h1
    exact add_right_cancel (by simpa using h1 : w.1 + e₁ y = 0 + e₁ y)
  let gV : C(↥V, VFC.Rn m) :=
    ⟨fun w => e₂ (ψ w) - e₂ y,
     (e₂.continuousOn.comp_continuous ψ.continuous hVs₂).sub continuous_const⟩
  let LV : C(↥V, VFC.Rn m) :=
    ⟨fun w => L w.1, L.continuous.comp continuous_subtype_val⟩
  have hgVm : Set.MapsTo gV ({v₀}ᶜ) ({(0 : VFC.Rn m)}ᶜ) := by
    intro w hw h
    have h1 : e₂ (ψ w) = e₂ y := sub_eq_zero.mp h
    exact hψm hw (e₂.injOn (hVs₂ w) hy₂ h1)
  have hLVm : Set.MapsTo LV ({v₀}ᶜ) ({(0 : VFC.Rn m)}ᶜ) := by
    intro w hw h
    exact hw (Subtype.ext (L.injective (h.trans (map_zero L).symm)))
  have hhom : ∀ a : HA.pointH ℤ v₀ m,
      HA.pointMap ℤ v₀ (0 : VFC.Rn m) m LV hLVm a =
        HA.pointMap ℤ v₀ (0 : VFC.Rn m) m gV hgVm a :=
    homotopy_linear_eq v₀ LV gV hLVm hgVm (fun w hw => by
      have hw0 : w.1 ≠ 0 := fun h => hw (Subtype.ext h)
      have hnorm_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr hw0
      have hlb := hL_lb w.1
      have herr := hVerr w
      change ‖e₂ (e₁.symm (w.1 + e₁ y)) - e₂ y - L w.1‖ < ‖L w.1‖
      linarith [mul_pos hc hnorm_pos])
  let iV : C(↥V, VFC.Rn m) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiV_m : Set.MapsTo iV ({v₀}ᶜ) ({(0 : VFC.Rn m)}ᶜ) :=
    fun _ h he => h (Subtype.ext he)
  have hstep1 : ∀ a : HA.pointH ℤ v₀ m,
      chartEquiv e₁ y hy₁ (HA.pointMap ℤ v₀ y m ψ hψm a) =
        HA.pointInclusion ℤ V (0 : VFC.Rn m) h0V m a := fun a => by
    have hm1 : Set.MapsTo (⟨fun w : ↥V => e₁ (ψ w) - e₁ y,
        (e₁.continuousOn.comp_continuous ψ.continuous hVs₁).sub continuous_const⟩ : C(↥V, VFC.Rn m))
        ({v₀}ᶜ) ({(0 : VFC.Rn m)}ᶜ) := by
      intro w hw h
      exact hψm hw (e₁.injOn (hVs₁ w) hy₁ (sub_eq_zero.mp h))
    rw [chartEquiv_comp_pointMap e₁ y hy₁ v₀ ψ hψ0 hVs₁ hψm hm1 a]
    unfold HA.pointInclusion
    change HA.pointMap ℤ v₀ (0 : VFC.Rn m) m _ hm1 a = HA.pointMap ℤ v₀ (0 : VFC.Rn m) m iV hiV_m a
    exact pointMap_congr ℤ v₀ (0 : VFC.Rn m) m _ iV
      (fun w => by
        show e₁ (e₁.symm (w.1 + e₁ y)) - e₁ y = w.1
        rw [e₁.right_inv (hVt w), add_sub_cancel_right])
      hm1 hiV_m a
  have hstep2 : ∀ a : HA.pointH ℤ v₀ m,
      chartEquiv e₂ y hy₂ (HA.pointMap ℤ v₀ y m ψ hψm a) =
        HA.pointInclusion ℤ V (0 : VFC.Rn m) h0V m a := fun a => by
    rw [chartEquiv_comp_pointMap e₂ y hy₂ v₀ ψ hψ0 hVs₂ hψm hgVm a, ← hhom a]
    have hcompL : HA.pointMap ℤ v₀ (0 : VFC.Rn m) m LV hLVm a =
        HA.pointMap ℤ (0 : VFC.Rn m) (0 : VFC.Rn m) m ⟨L, L.continuous⟩ (linear_punctured L)
          (HA.pointInclusion ℤ V (0 : VFC.Rn m) h0V m a) := by
      unfold HA.pointInclusion
      change HA.pointMap ℤ v₀ (0 : VFC.Rn m) m LV hLVm a =
        HA.pointMap ℤ (0 : VFC.Rn m) (0 : VFC.Rn m) m ⟨L, L.continuous⟩ (linear_punctured L)
          (HA.pointMap ℤ v₀ (0 : VFC.Rn m) m iV hiV_m a)
      rw [← pointMap_comp ℤ v₀ (0 : VFC.Rn m) (0 : VFC.Rn m) m iV ⟨L, L.continuous⟩
        hiV_m (linear_punctured L)]
      have hLm : Set.MapsTo ((⟨L, L.continuous⟩ : C(VFC.Rn m, VFC.Rn m)).comp iV)
          ({v₀}ᶜ) ({(0 : VFC.Rn m)}ᶜ) := (linear_punctured L).comp hiV_m
      exact pointMap_congr ℤ v₀ (0 : VFC.Rn m) m LV _ (fun _ => rfl) hLVm hLm a
    rw [hcompL]
    exact pointMap_linear_pos_det L hL_det _
  have hsurj : Function.Surjective (HA.pointMap ℤ v₀ y m ψ hψm) := by
    intro b'
    have hbij := HA.Impl.LocalExcision.pointExcision ℤ (VFC.Rn m) V hV_open (0 : VFC.Rn m) h0V m
    obtain ⟨a, ha⟩ := hbij.2 (chartEquiv e₁ y hy₁ b')
    exact ⟨a, (chartEquiv e₁ y hy₁).injective ((hstep1 a).trans ha)⟩
  obtain ⟨a, rfl⟩ := hsurj b
  exact (hstep2 a).trans (hstep1 a).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Transition
