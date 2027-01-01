import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.PointwiseLin

/-!
# Operator comparison (`OperatorCompare`)

Assembles `proved_of_smoothFrame` and `proved : OperatorCompare` (via `B.e_smooth`).
All accesses to `B : BundleData` use named field projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Basic

set_option maxHeartbeats 1600000


/-- **`OperatorCompare` under the smooth-frame hypothesis `SmoothFrame B`.**
Once `e_smooth : SmoothFrame B` is added to `BundleData`, `proved : OperatorCompare` is a
one-line application of this theorem to `B.e_smooth`. -/
theorem proved_of_smoothFrame :
    ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P),
        ∀ (B : BundleData I g p), SmoothFrame B →
          ∀ (Wsp Ysp : Type) [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
            [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
            (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
            (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
            (D : Wsp →L[ℝ] Ysp)
            (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
            (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
            (inc : CanonicalInclusions I g w p B RW RY evP evM evQ),
            ActsAsOperator B.bundle g.D.k RW RY D →
            (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap) →
            (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap) →
            (∀ j, IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt (evQ j).toLinearMap) →
            ∃ (b : g.D.S.E →L[ℝ] Ysp)
              (K : (↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub) × g.D.S.E) →L[ℝ] Ysp),
              IsCompactOperator K ∧
              ∀ x, (w.f p).D (inc.i x) =
                inc.j (((restrictedOperator D (continuousNodalSubspace B.pNode evP evM evQ B.TSub)).coprod b + K) x) := by
  intro I g w hg hw
  obtain ⟨-, -, -, -, -, -, -, -, hk, -, -, -, hΩo, hΩ0, -⟩ := hg.1
  have hΩ_nhds : g.D.Ω ∈ 𝓝 (0 : g.D.P) := hΩo.mem_nhds hΩ0
  obtain ⟨_, r_dom, _, hr_dom, hemb⟩ := hw.2.2.2.2.1
  obtain ⟨R, _, idx, hR, _, hmp⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic.proved I g w hg hw
  filter_upwards [hΩ_nhds, hw.2.2.2.2.2, hemb, hmp] with p hp ⟨hsp, heq, _⟩ hemp ⟨ζ, hζ⟩
  intro B hS Wsp Ysp _ _ _ _ _ _ RW RY D evP evM evQ inc hD _ _ _
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  set L := continuousNodalSubspace B.pNode evP evM evQ B.TSub
  have hdom : ∀ ξ' : (w.f p).X, ‖ξ'‖ ≤ r_dom → ξ' ∈ w.dom p := fun ξ' h => (hemp ξ').1 h
  have hζ_c2 : ∀ j, ContDiffOn ℝ 2 (ζ j) (Metric.ball 0 (2 * R)) := fun j => (hζ j).1
  have hζ_pts : ∀ j, ∀ ξ' ∈ Metric.ball (0 : (w.f p).X) (2 * R),
      ζ j ξ' ∈ disk 1 ∧ w.pts p ξ' j = g.c.pos p (idx j) (ζ j ξ') := fun j ξ' h =>
    ⟨((hζ j).2 ξ' h).1, ((hζ j).2 ξ' h).2.1⟩
  set t₀ : Mark I.r := fun j => ζ j 0
  have ht₀_disk2 : ∀ j, t₀ j ∈ disk 2 := fun j => by
    have h1 := (hζ_pts j 0 (Metric.mem_ball_self (by linarith))).1
    rw [disk, Metric.mem_ball, dist_zero_right] at h1 ⊢; linarith
  -- 1. Compact zero-order multiplier `M_Z : Wsp →L[ℝ] Ysp`.
  obtain ⟨M_Z, hM_Z_cpt, hM_Z_ae⟩ :=
    exists_compact_zeroOrder B.bundle (zeroOneMatrix hg hp B hS idx ht₀_disk2) (by omega) RW RY
  -- 2. Smooth `(0,1)`-sections `y_E k : Ysp` for the `g.D.S.E` basis.
  have hy_E_ex : ∀ k : Fin (Module.finrank ℝ g.D.S.E), ∃ y : Ysp,
      ∀ a : B.A, RY.sec y a =ᵐ[volume.restrict (B.bundle.S.core a)] β_E B idx t₀ k a := fun k =>
    RY.surj _ (mem_sobolevSections_of_smooth B.bundle.S B.bundle.F (g.D.k - 1) 2 (β_E B idx t₀ k)
      B.bundle.hasOpenOverlaps (fun a => β_E_smooth hg hp B hS idx ht₀_disk2 k (g.D.k - 1) a)
      (fun a b y hy => β_E_compat hg hp B idx ht₀_disk2 k a b hy))
  choose y_E hy_E using hy_E_ex
  let b : g.D.S.E →L[ℝ] Ysp :=
    ∑ k : Fin (Module.finrank ℝ g.D.S.E),
      ((perturbBasis g).coord k).toContinuousLinearMap.smulRight (y_E k)
  -- 3. Smooth `(0,1)`-sections `y_pt j c : Ysp` for the moving marked-point derivatives.
  have hy_pt_ex : ∀ p_jc : Fin I.r × Fin 2, ∃ y : Ysp,
      ∀ a : B.A, RY.sec y a =ᵐ[volume.restrict (B.bundle.S.core a)] β_pt B idx t₀ p_jc.1 p_jc.2 a :=
    fun p_jc => RY.surj _ (mem_sobolevSections_of_smooth B.bundle.S B.bundle.F (g.D.k - 1) 2
      (β_pt B idx t₀ p_jc.1 p_jc.2) B.bundle.hasOpenOverlaps
      (fun a => β_pt_smooth hg hp B hS idx ht₀_disk2 p_jc.1 p_jc.2 (g.D.k - 1) a)
      (fun a b y hy => β_pt_compat hg hp B hS idx ht₀_disk2 p_jc.1 p_jc.2 a b hy))
  choose y_pt hy_pt using hy_pt_ex
  let lam_pt : (Fin I.r × Fin 2) → (w.f p).X →L[ℝ] ℝ := fun p_jc =>
    (EuclideanSpace.proj p_jc.2).comp (fderiv ℝ (ζ p_jc.1) 0)
  let K_pt : (↥L × g.D.S.E) →L[ℝ] Ysp :=
    (∑ p_jc : Fin I.r × Fin 2, (lam_pt p_jc).smulRight (y_pt p_jc)).comp inc.i
  have hK_pt_cpt : IsCompactOperator K_pt := (isCompactOperator_sum_smulRight lam_pt y_pt).comp_clm inc.i
  let K_Z : (↥L × g.D.S.E) →L[ℝ] Ysp :=
    M_Z.comp (L.subtypeL.comp (ContinuousLinearMap.fst ℝ (↥L) g.D.S.E))
  have hK_Z_cpt : IsCompactOperator K_Z := hM_Z_cpt.comp_clm _
  let K : (↥L × g.D.S.E) →L[ℝ] Ysp := K_Z + K_pt
  have hK_cpt : IsCompactOperator K := hK_Z_cpt.add hK_pt_cpt
  refine ⟨b, K, hK_cpt, fun x => ?_⟩
  rcases x with ⟨ξ, e⟩
  refine form_ext hg hp hsp B fun a => ?_
  have hsub : B.bundle.S.core a ⊆ (B.bundle.S.chart a).target :=
    subset_closure.trans (B.bundle.S.relCompact_core a).2
  have hU : IsOpen (B.bundle.S.core a) := B.bundle.S.isOpen_core a
  obtain ⟨hfld_c1, hfld_ae⟩ := localFld_contDiffOn_and_ae_eq B hk RW RY evP evM evQ inc ξ e a
  have hD_ae : RY.sec (D ξ.val) a =ᵐ[volume.restrict (B.bundle.S.core a)]
      (B.bundle.localOperator a).applySmooth (localFld w B (inc.i (ξ, e)) a) :=
    ae_eq_applySmooth_of_contDiffOn (B.bundle.localOperator a) hU
      (B.bundle.localOperator_smoothElliptic a) hfld_c1 (hD ξ.val a) hfld_ae
  have hMZ_ae : RY.sec (M_Z ξ.val) a =ᵐ[volume.restrict (B.bundle.S.core a)]
      fun y => (Z_total B idx t₀ a y).mulVec (localFld w B (inc.i (ξ, e)) a y) := by
    filter_upwards [hM_Z_ae ξ.val a, hfld_ae] with y h1 h2
    rw [h1, h2]; rfl
  have hyE_ae : ∀ᵐ y ∂volume.restrict (B.bundle.S.core a),
      ∀ k : Fin (Module.finrank ℝ g.D.S.E), RY.sec (y_E k) a y = β_E B idx t₀ k a y :=
    ae_all_iff.2 fun k => hy_E k a
  have hypt_ae : ∀ᵐ y ∂volume.restrict (B.bundle.S.core a),
      ∀ p_jc : Fin I.r × Fin 2, RY.sec (y_pt p_jc) a y = β_pt B idx t₀ p_jc.1 p_jc.2 a y :=
    ae_all_iff.2 fun p_jc => hy_pt p_jc a
  have hZae : ∀ᵐ y ∂volume.restrict (B.bundle.S.core a),
      y ∉ {u : PlaneCoord | u ∈ (B.bundle.S.chart a).target ∧
        (point g p ((B.bundle.S.chart a).symm u)).val ∉ g.D.reg} :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 ((finite_singular_chart B a).measure_zero volume))
  set rhs : Ysp := ((restrictedOperator D L).coprod b + K) (ξ, e)
  have hj_ae : RY.sec rhs a =ᵐ[volume.restrict (B.bundle.S.core a)] formVal w B (inc.j rhs) a :=
    inc.j_form rhs a
  filter_upwards [ae_restrict_mem hU.measurableSet, hZae, hD_ae, hMZ_ae, hyE_ae, hypt_ae, hj_ae]
    with y hy_core hy_nsing h1 h2 h3 h4 h5
  have hy_tgt : y ∈ (B.bundle.S.chart a).target := hsub hy_core
  have hreg : (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg :=
    by_contra fun h => hy_nsing ⟨hy_tgt, h⟩
  have hdiff_y : DifferentiableAt ℝ (localFld w B (inc.i (ξ, e)) a) y :=
    (hfld_c1.differentiableOn le_rfl).differentiableAt (hU.mem_nhds hy_core)
  have hlin := pointwise_linearization hg hp heq hr_dom hdom hR idx hζ_c2 hζ_pts B hS a hy_tgt hreg
    (inc.i (ξ, e)) hdiff_y
  rw [inc.i_coeff ξ e] at hlin
  rw [hlin, ← h5]
  have hrhs_expand : rhs = D ξ.val + b e + M_Z ξ.val + K_pt (ξ, e) := by
    change (D ξ.val + b e) + (M_Z ξ.val + K_pt (ξ, e)) = _
    abel
  rw [hrhs_expand]
  simp only [map_add, Pi.add_apply, h1, h2]
  have hb_eval : RY.sec (b e) a y =
      ∑ k : Fin (Module.finrank ℝ g.D.S.E), ((perturbBasis g).repr e k) • β_E B idx t₀ k a y := by
    simp only [b, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, map_sum, _root_.map_smul,
      Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [h3 k]
  have hKpt_eval : RY.sec (K_pt (ξ, e)) a y =
      ∑ j : Fin I.r, ∑ c : Fin 2, (fderiv ℝ (ζ j) 0 (inc.i (ξ, e)) c) • β_pt B idx t₀ j c a y := by
    simp only [K_pt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, lam_pt, map_sum, _root_.map_smul,
      Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    rw [h4 (j, c)]; rfl
  rw [hb_eval, hKpt_eval]
  abel

/-- **`OperatorCompare` (`XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA_COMPARE`)**:
on the canonical inclusions, `(w.f p).D` intertwines with a compact perturbation of the
restricted unweighted operator `D`, using `B.e_smooth` via named projection only. -/
theorem proved : OperatorCompare := fun I g w hg hw =>
  (proved_of_smoothFrame I g w hg hw).mono fun _ hp B => hp B B.e_smooth

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Basic
end
